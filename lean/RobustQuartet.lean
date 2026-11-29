import Std

/-! Signed numbered parity rows of the side-thirteen robust matching compiler. -/

namespace RobustLift

abbrev Twin := Bool × Bool
abbrev Triple (α : Type) := α × α × α

def triple (f : α → β) (t : Triple α) : Triple β := (f t.1, f t.2.1, f t.2.2)
def parity (t : Triple Bool) := t.1 ^^ t.2.1 ^^ t.2.2
def pair (a d : Bool) : Twin := (a, a ^^ d)
def slope (p : Twin) := p.1 ^^ p.2
def atBit (p : Twin) (b : Bool) := if b then p.2 else p.1
def even : List Nat := [0,3,5,6]
def atAddress (p : Triple Twin) (t : Nat) : Bool :=
  parity (atBit p.1 (t.testBit 0), atBit p.2.1 (t.testBit 1), atBit p.2.2 (t.testBit 2))

inductive Kind where
  | clean
  | odd (special inverted : Bool)
deriving Repr, DecidableEq

def Kind.rhs (k : Kind) (t : Nat) : Bool :=
  match k with
  | .clean => false
  | .odd special inverted => (t == (if special then 5 else 0)) ^^ inverted

structure Group where
  fibers : Triple Nat
  kind : Kind
deriving Repr, DecidableEq

structure Signed where
  names : Triple Nat
  neg : Triple Bool
deriving Repr, DecidableEq

def bits3 (n : Nat) : Triple Bool := (n.testBit 0,n.testBit 1,n.testBit 2)

def allowedCorner (b : Bool) (j : Nat) : Nat :=
  if b then (match j%3 with | 0 => 3 | 1 => 5 | _ => 6)
  else (match j%4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 7)

theorem corner_parity (b : Bool) (j : Nat) :
    parity (bits3 (allowedCorner b j)) = !b := by
  cases b
  · have h : j%4 < 4 := Nat.mod_lt _ (by decide)
    have cases' : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
    rcases cases' with h | h | h | h <;> simp [allowedCorner,h] <;> decide
  · have h : j%3 < 3 := Nat.mod_lt _ (by decide)
    have cases' : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
    rcases cases' with h | h | h <;> simp [allowedCorner,h] <;> decide

def name (fiber : Nat) (side : Bool) := 2*fiber+side.toNat+1

def signed (g : Group) (index t : Nat) : Signed :=
  ⟨(name g.fibers.1 (t.testBit 0), name g.fibers.2.1 (t.testBit 1),
    name g.fibers.2.2 (t.testBit 2)), bits3 (allowedCorner (g.kind.rhs t) (index+t))⟩

def wrong (w : Nat → Bool) (r : Signed) : Bool :=
  !(parity ((w r.names.1 ^^ r.neg.1), (w r.names.2.1 ^^ r.neg.2.1),
             (w r.names.2.2 ^^ r.neg.2.2)))

def readPair (w : Nat → Bool) (i : Nat) : Twin := (w (name i false),w (name i true))

theorem read_side (w : Nat → Bool) (i : Nat) (b : Bool) :
    w (name i b) = atBit (readPair w i) b := by cases b <;> rfl

private theorem signedXor (u v w a b c : Bool) :
    (!(parity (u ^^ a,v ^^ b,w ^^ c))) = (parity (u,v,w) ^^ !parity (a,b,c)) := by
  cases u <;> cases v <;> cases w <;> cases a <;> cases b <;> cases c <;> decide

theorem wrong_signed (w : Nat → Bool) (g : Group) (index t : Nat) :
    wrong w (signed g index t) = (atAddress (triple (readPair w) g.fibers) t ^^ g.kind.rhs t) := by
  unfold wrong signed
  rw [signedXor]
  change (parity (_,_,_) ^^ !parity (bits3 (allowedCorner _ _))) = _
  rw [corner_parity, Bool.not_not]
  simp only [read_side, atAddress, triple]

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | a::l => f a + total f l

theorem total_append (f : α → Nat) (a b : List α) :
    total f (a++b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem total_map (f : β → Nat) (g : α → β) (xs : List α) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

theorem total_congr (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]; rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem total_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem term_le (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) : f x ≤ total f xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with h | h
    · subst y; simp [total]
    · have := ih h; simp only [total]; omega

def cost (k : Kind) (p : Triple Twin) :=
  total (fun t => (atAddress p t ^^ k.rhs t).toNat) even

def groupCost (w : Nat → Bool) (g : Group) := cost g.kind (triple (readPair w) g.fibers)

theorem numbered_group_cost (w : Nat → Bool) (g : Group) (idx : Nat) :
    total (fun r => (wrong w r).toNat) (even.map (signed g idx)) = groupCost w g := by
  rw [total_map]; unfold groupCost cost
  exact total_congr _ _ _ (fun t _ => congrArg Bool.toNat (wrong_signed w g idx t))

def numberedRows : Nat → List Group → List Signed
  | _, [] => []
  | i, g::gs => even.map (signed g i) ++ numberedRows (i+1) gs

theorem numbered_cost (w : Nat → Bool) (gs : List Group) (start : Nat) :
    total (fun r => (wrong w r).toNat) (numberedRows start gs) = total (groupCost w) gs := by
  induction gs generalizing start with
  | nil => rfl
  | cons g gs ih => simp only [numberedRows,total_append,numbered_group_cost,ih,total]

private theorem oddTable : ∀ (a b c d e f sp inv : Bool),
    let n := cost (.odd sp inv) ((a,b),(c,d),(e,f))
    n=1 ∨ n=3 := by decide

theorem odd_cost (p : Triple Twin) (sp inv : Bool) :
    cost (.odd sp inv) p = 1 ∨ cost (.odd sp inv) p = 3 := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  exact oddTable a b c d e f sp inv

private theorem cleanTable : ∀ (a b c d e f : Bool),
    let p : Triple Twin := ((a,b),(c,d),(e,f))
    let n := cost .clean p
    (n=0 ∨ n=2 ∨ n=4) ∧
    (slope p.1 ≠ slope p.2.1 ∨ slope p.2.1 ≠ slope p.2.2 → n=2) := by decide

theorem clean_cost (p : Triple Twin) :
    (cost .clean p=0 ∨ cost .clean p=2 ∨ cost .clean p=4) ∧
    (slope p.1 ≠ slope p.2.1 ∨ slope p.2.1 ≠ slope p.2.2 → cost .clean p=2) := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  exact cleanTable a b c d e f

end RobustLift
