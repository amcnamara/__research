import PhysicalPnp.MachineReduction
import Mathlib.Data.Fintype.Pi

/-! Finite streaming programs with unary cursors on the original input and a
separate append-only output. At cursor r the program sees the raw mark and
whether each other cursor lies strictly to its right. Two such comparisons
can test equality. Every branch function acts on a fixed finite alphabet. -/
namespace PhysicalPnp.HistoryWriter.Stream

open ConeLoader

structure View (R : Type) where
  raw : Mark
  right : Option R → Bool

inductive Choice (K : Type) | stay (next : K) | bump (next : K) | reset (next : K)

inductive Op (R K : Type) where
  | point (cursor : R) (choose : View R → Choice K)
  | emit (bit : Bool) (next : K)

abbrev Graph (R Q : Type) := Q→Op R (Option Q)

structure Bank (R : Type) where
  reg : R→ℕ
  out : Word

def zero (R : Type) : Bank R := ⟨fun _=>0,[]⟩

def at_ (b : Bank R) : Option R→ℕ | none=>b.out.length | some r=>b.reg r

def view (x : Word) (b : Bank R) (r : R) : View R :=
  ⟨layout x [] (b.reg r),fun j=>decide (b.reg r<at_ b j)⟩

def set [DecidableEq R] (b : Bank R) (r : R) (v : ℕ) : Bank R :=
  {b with reg:=Function.update b.reg r v}

def push (b : Bank R) (bit : Bool) : Bank R := {b with out:=b.out++[bit]}

def next [DecidableEq R] (x : Word) (b : Bank R) : Op R K→K×Bank R
  | .emit bit q => (q,push b bit)
  | .point r choose => match choose (view x b r) with
    | .stay q => (q,b)
    | .bump q => (q,set b r (b.reg r+1))
    | .reset q => (q,set b r 0)

/-- Stop before executing the end label, so sequential subroutines compose. -/
inductive Path [DecidableEq R] (G : Graph R Q) (x : Word) :
    Option Q→Bank R→ℕ→Option Q→Bank R→Prop where
  | nil (q b) : Path G x q b 0 q b
  | step {q b u p c} : Path G x (next x b (G q)).1 (next x b (G q)).2 u p c →
      Path G x (some q) b (u+1) p c

theorem Path.append [DecidableEq R] {G : Graph R Q} {x : Word}
    {p q r : Option Q} {a b c : Bank R} {t u : ℕ}
    (one : Path G x p a t q b) (two : Path G x q b u r c) : Path G x p a (t+u) r c := by
  induction one with
  | nil => simpa using two
  | @step q b t p c h ih =>
    rw [show (t+1)+u=(t+u)+1 by omega]
    exact .step (ih two)

def Bounded (b : Bank R) (h : ℕ) := ∀r, at_ b r≤h

theorem bounded_next [DecidableEq R] (x : Word) (b : Bank R) (o : Op R K) (bounded : Bounded b h) :
    Bounded (next x b o).2 (h+1) := by
  intro j
  have old := bounded j
  cases o with
  | emit bit q =>
    cases j with
    | none => simpa [at_,push,next] using Nat.succ_le_succ old
    | some r => exact old.trans (by omega)
  | point r f =>
    have keep (v : ℕ) (small : v≤h+1) : at_ (set b r v) j≤h+1 := by
      cases j with
      | none => exact old.trans (by omega)
      | some s =>
        by_cases e : s=r
        · simpa [set,at_,e] using small
        · simpa [set,at_,e] using old.trans (Nat.le_succ h)
    cases eq : f (view x b r) with
    | stay q => simpa [next,eq] using old.trans (Nat.le_succ h)
    | bump q => exact (by simpa [next,eq] using keep _ (Nat.succ_le_succ (bounded (some r))))
    | reset q => exact (by simpa [next,eq] using keep 0 (Nat.zero_le _))

def eval [DecidableEq R] (G : Graph R Q) (x : Word) : ℕ→Option Q→Bank R→Option Q×Bank R
  | 0,q,b => (q,b)
  | _+1,none,b => (none,b)
  | t+1,some q,b => let (p,c):=next x b (G q); eval G x t p c

theorem Path.value [DecidableEq R] {G : Graph R Q} {x : Word}
    {p q : Option Q} {a b : Bank R} {t : ℕ} (h : Path G x p a t q b) :
    eval G x t p a=(q,b) := by
  induction h with
  | nil => rfl
  | step h ih => exact ih

end PhysicalPnp.HistoryWriter.Stream
