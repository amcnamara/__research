import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace ConditioningAPassiveParity

/-- Reciprocal of one plus the number of other surviving words.
A quadratic majorant uses only the conditional first two moments. -/
theorem majorant (z m r : ℝ) (hz : 0 ≤ z) (hr : (1+z)*r = 1) :
    (1+m)^2*r ≤ 1+m-(z-m)+(z-m)^2 := by
  have h := mul_nonneg hz (sq_nonneg (z-m))
  have pos : 0 < 1+z := by linarith
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [h, congrArg (fun t : ℝ => t*(1+m)^2) hr]

/-- The averaged majorant and variance bound yield an estimate uniform in hash width.
Here N counts all original words, and p is survival at that width. -/
theorem weight (N m p v : ℝ) (hm : 0 ≤ m) (hp : p ≤ 1)
    (hv : 0 ≤ v) (identity : m = (N-1)*p)
    (moments : (1+m)^2*v ≤ 1+m+m) : N*(p*v) ≤ 2 := by
  have h : (1+m)*v ≤ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+m by linarith)
    nlinarith only [moments]
  nlinarith only [h, mul_le_mul_of_nonneg_right hp hv, congrArg (fun t : ℝ => t*v) identity]

theorem squareMass {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (bounds : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ a)
    (total : (∑ i ∈ s, w i) ≤ 1) : (∑ i ∈ s, w i ^ 2) ≤ a := by
  calc
    _ ≤ ∑ i ∈ s, a * w i := Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (bounds i hi).2 (bounds i hi).1
    _ ≤ a := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left total ha

#print axioms majorant
#print axioms weight
#print axioms squareMass
end ConditioningAPassiveParity
