import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! The target on a unique old word, and the two cases for the
degree-two columns in the centered Euler identity. -/

namespace MeasuredNames
variable {R I : Type*} [CommRing R]

theorem firstOrder (a : R) (square : a^2 = 0) (c : I → R) (s : Finset I) :
    (∏ i ∈ s, (1 + a * c i)) = 1 + a * ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    calc
      _ = 1 + a * (c i + ∑ j ∈ s, c j) + a^2*c i*(∑ j ∈ s, c j) := by ring
      _ = _ := by rw [square, zero_mul, zero_mul, add_zero]

-- Formal multiplicities of degrees zero, one, two in characteristic two.
theorem split (z a b c : R) (two : (2 : R) = 0) :
    z * (b + 2 * c * z) - (a + b*z + c*z^2) = a + c*z^2 := by
  calc
    _ = a + c*z^2 - 2*a := by ring
    _ = _ := by rw [two, zero_mul, sub_zero]

-- If the correction columns vanish in the target row, matching the
-- first coefficient by their linear combination fixes the requested bit.
theorem requested (S : Finset I) (q x : I → R) (b : R)
    (h : b + ∑ i ∈ S, q i * x i = 0) (two : (2 : R) = 0) :
    b = ∑ i ∈ S, q i * x i := by
  have K : b + b = 0 := by rw [← two_mul, two, zero_mul]
  exact add_left_cancel (K.trans h.symm)

#print axioms firstOrder
#print axioms split
#print axioms requested
end MeasuredNames
