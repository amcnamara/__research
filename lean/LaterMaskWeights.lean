import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace LaterMaskWeights

/-- The square root of the forced mass times the number of survivors. -/
theorem distinctSums (n p : ℝ)
    (pairs : (1+n*(n-1)/2)*p^2 ≤ 1) : n*p ≤ 2 := by
  have pair : n^2 ≤ 4*(1+n*(n-1)/2) := by nlinarith [sq_nonneg (n-1)]
  nlinarith only [mul_le_mul_of_nonneg_right pair (sq_nonneg p), pairs, sq_nonneg (n*p-2)]

/-- t is mean occupancy times mean square-root weight, c is the covariance loss. -/
theorem meanWeight (t c : ℝ) (cap : t ≤ 2+c) (covar : c^2 ≤ t) : t ≤ 4 := by
  have : c ≤ 2 := by nlinarith [sq_nonneg (c-2)]
  linarith

/-- The same estimate applies after conditioning on survival of the first
field projection of a label, whether that projection solves the verifier or not. -/
theorem coefficient {ι : Type} (s : Finset ι) (power moment : ι → ℝ)
    (L pi : ℝ) (budget : (∑ a ∈ s, power a) ≤ 1)
    (h : ∀ a ∈ s, 0 ≤ power a ∧ L*moment a ≤ 4*pi)
    (hpi : 0 ≤ pi) : L * (∑ a ∈ s, power a * moment a) ≤ 4*pi := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ a ∈ s, power a * (4*pi) := Finset.sum_le_sum fun a ha => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h a ha).2 (h a ha).1
    _ ≤ 4*pi := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right budget (by linarith : 0 ≤ 4*pi)

/-- Width score after factoring out the response norm. -/
theorem score (w p q L pi : ℝ) (hw : w^2 ≤ p*q) (hq : 0 ≤ q)
    (hL : 0 ≤ L)
    (common : L*p ≤ 4) (label : L*q ≤ 4*pi) : (L*w)^2 ≤ 16*pi := by
  nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg L),
    mul_le_mul common label (mul_nonneg hL hq) (by linarith)]

#print axioms distinctSums
#print axioms meanWeight
#print axioms coefficient
#print axioms score
end LaterMaskWeights
