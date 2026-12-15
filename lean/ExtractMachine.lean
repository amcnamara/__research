import ExtractTape

/-! Reader is a semantic interface. A machine here has only finite control,
two binary stacks and three unary address heads. One new random bit is
available per transition, including during preparation. The read-only
input array is described explicitly. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


open Source Schedule

namespace Machine

abbrev Bus := Fin 15 → ℕ → ℕ → ℕ → Bit

/-- Serialize the public fields with a one-bit payload at each address.
The first eight ports encode the eight forbidden readings. The other
ports give length, widths, row constants, row entries, mask and polarity. -/
def data (p : Query) : Bus := fun d i j k =>
  if d.val < 8 then
    if hi : i < p.N then
      if hj : j < p.N then
        if hk : k < p.N then
          mark (p.formula ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (unpack 3 d.val 0) (unpack 3 d.val 1)
            (unpack 3 d.val 2))
        else 0
      else 0
    else 0
  else if d.val=8 then mark (i < p.N)
  else if d.val=9 then mark (i < p.seed.1.1.val)
  else if d.val=10 then mark (i < p.seed.1.2.val)
  else if d.val=11 then
    if hi : i < q p.N - 1 then p.seed.2.1 ⟨i,hi⟩ else 0
  else if d.val=12 then
    if hi : i < q p.N - 1 then
      if hj : j < p.N then p.seed.2.2 ⟨j,hj⟩ ⟨i,hi⟩ else 0
    else 0
  else if d.val=13 then
    if hi : i < widthTag p.N then p.mask ⟨i,hi⟩ else 0
  else p.polarity

def extent (N : ℕ) := N + q N + widthTag N

def restrict (b : ℕ) (p : Bus) : Bus := fun d i j k =>
  if i < b ∧ j < b ∧ k < b then p d i j k else 0

def raw (p : Query) : Bus := restrict (extent p.N) (data p)

/-- Finitely many move and stack commands. -/
def shift (m : Fin 3) (i : ℕ) := if m=0 then i else if m=1 then i+1 else i-1

def update (d : Fin 4) (s : List Bit) :=
  if d=0 then s else if d=1 then s.tail else if d=2 then 0::s else 1::s

structure Step (n : ℕ) where
  state : Fin (n+1)
  left : Fin 4
  right : Fin 4
  i : Fin 3
  j : Fin 3
  k : Fin 3

structure Code where
  n : ℕ
  halt : Fin (n+1) → Option Bit
  port : Fin (n+1) → Fin 15
  step : Fin (n+1) → Option Bit → Option Bit → Bit → Bit → Step n

structure Config (n : ℕ) where
  state : Fin (n+1)
  left : List Bit
  right : List Bit
  i : ℕ
  j : ℕ
  k : ℕ

namespace Code
variable (C : Code)

def start : Config C.n := ⟨0,[],[],0,0,0⟩

def advance (p : Bus) (s : Config C.n) (coin : Bit) : Config C.n :=
  match C.halt s.state with
  | some _ => s
  | none =>
    let a := C.step s.state s.left.head? s.right.head? (p (C.port s.state) s.i s.j s.k) coin
    ⟨a.state,update a.left s.left,update a.right s.right,shift a.i s.i,shift a.j s.j,
      shift a.k s.k⟩

def exec (p : Bus) (r : Stream) : ℕ → Config C.n
  | 0 => C.start
  | t+1 => C.advance p (exec p r t) (r t)

def out (p : Bus) (r : Stream) (t : ℕ) := C.halt (C.exec p r t).state

theorem prefix_eq (p : Bus) (r s : Stream) (t : ℕ) (e : ∀ i, i < t → r i = s i) :
    C.exec p r t = C.exec p s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [exec,exec,ih (by intro i hi; exact e i (by omega)),e t (by omega)]

theorem sticky (p : Bus) (r : Stream) {t u : ℕ} (h : t ≤ u) {b : Bit}
    (done : C.out p r t = some b) : C.out p r u = some b := by
  induction u, h using Nat.le_induction with
  | base => exact done
  | succ u _ ih =>
    unfold out at ih ⊢
    rw [exec,advance,ih]
    exact ih

def reader : Reader Query where
  run p t w := C.out (raw p) (Layout.extend w) t
  stable := by
    intro p t u h w b done
    refine C.sticky (raw p) (Layout.extend w) h ?_
    unfold out at done ⊢
    rw [← C.prefix_eq (raw p) (Layout.extend (cut h w)) (Layout.extend w) t (by
      intro i hi
      simp [Layout.extend,hi,lt_of_lt_of_le hi h,cut])]
    exact done

/-- Bounds all dynamic storage and all public addresses reached during
the capped computation, irrespective of the history or promise. -/
def small (s : Config C.n) (t : ℕ) : Prop :=
  s.left.length ≤ t ∧ s.right.length ≤ t ∧ s.i ≤ t ∧ s.j ≤ t ∧ s.k ≤ t

theorem storage (p : Bus) (r : Stream) (t : ℕ) : C.small (C.exec p r t) t := by
  have move (m : Fin 3) (i b : ℕ) (h : i ≤ b) : shift m i ≤ b+1 := by
    unfold shift; split_ifs <;> omega
  have push (d : Fin 4) (l : List Bit) (b : ℕ) (h : l.length ≤ b) :
      (update d l).length ≤ b+1 := by
    unfold update; split_ifs <;> (try simp only [List.length_tail,List.length_cons]) <;> omega
  induction t with
  | zero => simp [exec,start,small]
  | succ t ih =>
    obtain ⟨l,r',i,j,k⟩ := ih
    rw [exec,advance]
    split
    · exact ⟨l.trans (Nat.le_succ _),r'.trans (Nat.le_succ _),i.trans (Nat.le_succ _),
        j.trans (Nat.le_succ _),k.trans (Nat.le_succ _)⟩
    · exact ⟨push _ _ _ l,push _ _ _ r',move _ _ _ i,move _ _ _ j,move _ _ _ k⟩

end Code

/-- Negative control. Stability and a zero clock alone let the answer be
an arbitrary function of the public object, with no code restriction. -/
def immediate (f : Query → Bit) : Reader Query where
  run p _ _ := some (f p)
  stable := by intro p _ _ _ _ _ h; exact h

theorem free_oracle (f : Query → Bit) (p : Query) {t} (w : Bits t) :
    (immediate f).ticks p w = 0 := by simp [Reader.ticks,immediate]

#print axioms Code.reader
#print axioms Code.storage
#print axioms free_oracle
end Machine
end
end PublicExtraction
