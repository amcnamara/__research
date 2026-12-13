import Std

namespace CubicPrismOffset

def mass (rows : List (Bool × Bool)) (pick : Bool → Bool → Bool) : Nat :=
  (rows.map (fun (x,y) => (pick x y).toNat)).sum

/-- Count two independent encoded columns and their sum by the size of the union. -/
theorem countThree (rows : List (Bool × Bool)) :
    mass rows (fun x _ => x) + mass rows (fun _ y => y) + mass rows xor =
      2 * mass rows (fun x y => x || y) := by
  induction rows with
  | nil => decide
  | cons pair rows ih =>
    rcases pair with ⟨x,y⟩
    cases x <;> cases y <;> simp [mass] at * <;> omega

/-- Two columns with all three nonzero combinations of weight ≥ δ. -/
theorem cover (rows : List (Bool × Bool)) (δ : Nat)
    (ha : δ ≤ mass rows (fun x _ => x)) (hb : δ ≤ mass rows (fun _ y => y))
    (hc : δ ≤ mass rows xor) :
    3 * δ ≤ 2 * mass rows (fun x y => x || y) := by
  rw [← countThree]
  omega

/-- a is the number of active encoded slices. Each active matrix has twice its
    weight ≥ 3 δ², by applying the two-column argument again. -/
theorem heavy (U δ a w : Nat) (pos : U > 0)
    (distance : 63 * U ≤ 64 * δ)
    (slices : 3 * δ ≤ 2 * a)
    (total : 3 * δ^2 * a ≤ 2 * w) :
    2 * U^3 < w := by
  have x := Nat.pow_le_pow_left distance 3
  rw [Nat.mul_pow, Nat.mul_pow] at x
  have y := Nat.mul_le_mul_left (3 * δ^2) slices
  have p : 3 * δ^2 * (3 * δ) = 9 * δ^3 := by
    rw [show 9 = 3*3 from rfl, Nat.pow_succ δ 2]
    ac_rfl
  have q : 3 * δ^2 * (2 * a) = 2 * (3 * δ^2 * a) := by ac_rfl
  rw [p,q] at y
  have z : 0 < U^3 := Nat.pow_pos pos
  omega

#print axioms countThree
#print axioms cover
#print axioms heavy
end CubicPrismOffset
