import Std

namespace PrismMatchingParity

def bits : List Bool := [false, true]

/-- Internal edge choices of a triangle, conditioned on the three external incidences. -/
def triangle (left slot right : Bool) : Nat :=
  (bits.map fun ab =>
    (bits.map fun bc =>
      (bits.map fun ca =>
        if left.toNat + ab.toNat + ca.toNat = 1 ∧
           slot.toNat + ab.toNat + bc.toNat = 1 ∧
           right.toNat + bc.toNat + ca.toNat = 1 then 1 else 0).sum).sum).sum

theorem triangle_count (a x b : Bool) :
    triangle a x b = if a ^^ x ^^ b then 1 else 0 := by
  cases a <;> cases x <;> cases b <;> decide

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

def odd : Nat → Bool
  | 0 => false
  | n + 1 => !(odd n)

/-- Join on each successive internal carry and sum over its two possible values. -/
def chain : List Bool → Bool → Bool → Nat
  | [], a, b => if a = b then 1 else 0
  | x :: xs, a, b =>
      triangle a x false * chain xs false b + triangle a x true * chain xs true b

theorem chain_count (xs : List Bool) (a b : Bool) :
    chain xs a b = if parity xs = (a ^^ b ^^ odd xs.length) then 1 else 0 := by
  induction xs generalizing a with
  | nil => cases a <;> cases b <;> decide
  | cons x xs ih =>
    rw [chain, triangle_count, triangle_count, ih false, ih true, parity, List.length_cons, odd]
    generalize parity xs = p
    generalize odd xs.length = t
    cases a <;> cases b <;> cases x <;> cases p <;> cases t <;> decide

/-- Attach the final leaf exactly when the prescribed parity differs from the arity parity. -/
theorem pinned_chain (xs : List Bool) (target : Bool) :
    chain xs false (odd xs.length ^^ target) = if parity xs = target then 1 else 0 := by
  rw [chain_count]
  have cancel : ∀ x y : Bool, (false ^^ (x ^^ y) ^^ x) = y := by decide
  rw [cancel]

/-- Adding a three-edge detour either uses its middle edge or consumes both endpoints. -/
def paths : Nat → Bool → Bool → Nat
  | 0, a, b => if !a && !b then 1 else 0
  | n + 1, a, b => paths n a b + if a && b then paths n false false else 0

theorem detour_count (n : Nat) (a b : Bool) :
    paths n a b = if a = b then (if a then n else 1) else 0 := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> decide
  | succ n ih =>
    rw [paths, ih, ih]
    cases a <;> cases b <;> rfl

#print axioms triangle_count
#print axioms chain_count
#print axioms pinned_chain
#print axioms detour_count

end PrismMatchingParity
