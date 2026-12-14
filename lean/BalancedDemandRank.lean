import Std

namespace BalancedDemandRank

/-- A prefix node with zero-branch length z, child multiplicity d and
    a selected local index r followed by suffix rank s. -/
def place (z d : Nat) (b : Bool) (r s : Nat) :=
  (if b then z else 0) + (r + d*s)

def read (z d i : Nat) : Bool × Nat × Nat :=
  let x := decide (i ≥ z)
  let j := i - if x then z else 0
  (x,j % d,j / d)

theorem localInverse (z d r s : Nat) (b : Bool) (hd : r < d)
    (hz : b = false → r + d*s < z) : read z d (place z d b r s) = (b,r,s) := by
  have p : 0 < d := by omega
  have m : (r+d*s) % d = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have v : (r+d*s) / d = s := by
    rw [Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hd, Nat.zero_add]
  cases b with
  | false =>
    have h : ¬ r+d*s ≥ z := by specialize hz rfl; omega
    simp [place, read, h, m, v]
  | true =>
    have h : z+(r+d*s) ≥ z := by omega
    have e : z+(r+d*s)-z = r+d*s := by omega
    simp [place, read, h, e, m, v]

theorem localRebuild (z d i : Nat) :
    let t := read z d i
    place z d t.1 t.2.1 t.2.2 = i := by
  by_cases hi : i ≥ z
  · simp [read, place, hi, Nat.mod_add_div, Nat.add_sub_of_le hi]
  · simp [read, place, hi, Nat.mod_add_div]

/-- Verified code and word inputs exchange sides, everything else fixed. -/
def exchange {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → Option B) (g : B → Option A) : Sum A B → Sum A B
  | .inl a =>
    match f a with
    | some b => if g b = some a then .inr b else .inl a
    | none => .inl a
  | .inr b =>
    match g b with
    | some a => if f a = some b then .inl a else .inr b
    | none => .inr b

theorem exchangeTwice {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → Option B) (g : B → Option A) (x : Sum A B) :
    exchange f g (exchange f g x) = x := by
  cases x with
  | inl a =>
    cases h : f a with
    | none => simp [exchange, h]
    | some b =>
      by_cases e : g b = some a <;> simp [exchange, h, e]
  | inr b =>
    cases h : g b with
    | none => simp [exchange, h]
    | some a =>
      by_cases e : f a = some b <;> simp [exchange, h, e]

#print axioms localInverse
#print axioms localRebuild
#print axioms exchangeTwice
end BalancedDemandRank
