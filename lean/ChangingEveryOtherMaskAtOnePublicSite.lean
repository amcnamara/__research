import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace ChangingEveryOtherMaskAtOnePublicSite

/-- After multiplying the signed gain by the number of sites, each
    regular level pays the cost at the following one. -/
theorem chain (A B : ℕ → ℚ) (m s : ℚ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (hs : 1 ≤ s)
    (hz : A 0 = 0) (step : ∀ i, 4*m*A (i+1) ≤ B i) (d : ℕ) :
    4*(∑ i ∈ Finset.range d, ((m-s)*A i-s*B i)) +
      3*(∑ i ∈ Finset.range d, B i) + 4*m*A d ≤ 0 := by
  induction d with
  | zero => simp [hz]
  | succ i ih =>
    simp only [Finset.sum_range_succ]
    linarith [step i, mul_nonneg (by linarith : 0 ≤ s) (ha i),
      mul_nonneg (sub_nonneg.mpr hs) (hb i)]

/-- A final coupled pair moves all the way to the empty mask. -/
theorem last (A B : ℕ → ℚ) (m s U W : ℚ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (hs : 1 ≤ s)
    (hz : A 0 = 0) (step : ∀ i, 4*m*A (i+1) ≤ B i) (d : ℕ)
    (hm : 0 ≤ m) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (final : 4*m*U ≤ ∑ i ∈ Finset.range d, B i) :
    (∑ i ∈ Finset.range d, ((m-s)*A i-s*B i)) + ((m-s)*U-s*W) ≤ -W := by
  have h := chain A B m s ha hb hs hz step d
  linarith [mul_nonneg hm (ha d), mul_nonneg hm hu,
      mul_nonneg (by linarith : 0 ≤ s) hu, mul_nonneg (sub_nonneg.mpr hs) hw]

/-- A held coordinate has at most s-1 partners in the changed set. -/
theorem half (m s R : ℚ) (hm : 1 < m) (hs : s ≤ m)
    (mask : (m-1)*R ≤ s-1) : (m-s)*R-s ≤ -1 := by
  by_contra! h
  have bad := mul_pos (sub_pos.mpr hm) (sub_pos.mpr h)
  linarith [mul_le_mul_of_nonneg_left mask (sub_nonneg.mpr hs), sq_nonneg (s-1)]

#print axioms chain
#print axioms last
#print axioms half
end ChangingEveryOtherMaskAtOnePublicSite
