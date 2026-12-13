import Std

namespace ExchangedPrismLanes

/-- The fixed signs sit on the two receiving ports. -/
def wires (x y left right : Bool) : Bool × Bool := (xor x left, xor y right)

theorem survives (x y left right : Bool) :
    wires x y left right = wires y x left right ↔ x = y := by
  cases x <;> cases y <;> cases left <;> cases right <;> decide

/-- A difference bit changes both receiving wires, independent of the sign. -/
theorem charge (x y left right swapped : Bool) :
    let direct := wires x y left right
    let current := if swapped then wires y x left right else direct
    let changed := swapped && xor x y
    current = (xor direct.1 changed, xor direct.2 changed) := by
  cases x <;> cases y <;> cases left <;> cases right <;> cases swapped <;> decide

/-- Explicit words, with the final parity supplied. -/
def choices : Nat → Bool → List (List Bool)
  | 0, b => if b then [] else [[]]
  | n+1, b => (choices n b).map (false :: ·) ++ (choices n (!b)).map (true :: ·)

theorem half (n : Nat) (p : Bool) : (choices (n+1) p).length = 2^n := by
  induction n generalizing p with
  | zero => cases p <;> decide
  | succ n ih =>
    rw [choices, List.length_append, List.length_map, List.length_map, ih, ih, Nat.pow_succ]
    omega

theorem split (k j : Nat) (p q : Bool) :
    (choices (k+1) p).length * (choices (j+1) q).length = 2^(k+j) := by
  rw [half, half, Nat.pow_add]

/-- On a common denominator, a sampled atom of mass x earns min x y from
    each of n eligible targets. There is just one copy of x in the global budget. -/
theorem payOnce (n x y : Nat) :
    n * min x y ≤ x + (n-1) * y := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, Nat.succ_sub_one]
    rw [Nat.add_comm x]
    exact Nat.add_le_add (Nat.mul_le_mul_left n (by omega)) (by omega)

#print axioms survives
#print axioms charge
#print axioms half
#print axioms split
#print axioms payOnce
end ExchangedPrismLanes
