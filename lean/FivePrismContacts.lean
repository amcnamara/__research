import SpacedPrismFlags

namespace FivePrismContacts
variable {I : Type} [Fintype I]

/-- Compare two choices in the same box, including all forced-vacant keys.
    The term q' - 1 is nonpositive. This picks the right direction for the
    lower comparison on weights without granting a second set of weights. -/
theorem shifted (k δ a c m : ℝ) (w w' q q' : I → ℝ)
    (hk : 1 ≤ k) (sw : 0 < ∑ i, w i)
    (mass : ∀ i, 0 ≤ w i ∧ w i ≤ k*w' i ∧ w' i ≤ k*w i)
    (odds : ∀ i, q' i ≤ 1 ∧ q' i ≤ δ + k*q i)
    (ha : (a - 1)*(∑ i, w i) = m + ∑ i, w i*q i)
    (hc : (c - 1)*(∑ i, w' i) = m + ∑ i, w' i*q' i) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ k^2 ∧ d*(c-2) ≤ k*(a-1)+δ-1 := by
  have hk' : 0 ≤ k := by linarith
  have xl : (∑ i, w i) ≤ k * ∑ i, w' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (mass i).2.1
  have xu : (∑ i, w' i) ≤ k * ∑ i, w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (mass i).2.2
  refine ⟨k * (∑ i, w' i) / ∑ i, w i, (le_div_iff₀ sw).mpr (by simpa using xl),
    (div_le_iff₀ sw).mpr (by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left xu hk'), ?_⟩
  have cut : (∑ i, (k*(w' i*q' i) - k*w' i)) ≤
      ∑ i, ((δ - 1)*w i + k*(w i*q i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonpos_right (mass i).2.1 (sub_nonpos.mpr (odds i).1),
      mul_le_mul_of_nonneg_left (odds i).2 (mass i).1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at cut
  rw [div_mul_eq_mul_div, div_le_iff₀ sw]
  linarith only [cut, congrArg (fun x => k*x) ha, congrArg (fun x => k*x) hc]

/-- The large-denominator case uses d ≥ 1 and the small one uses d ≤ k². -/
theorem width (a c d : ℝ) (pa : 1 ≤ a) (ac : a ≤ c)
    (dl : 1 ≤ d) (du : d ≤ ((273/100)^2)^2)
    (bound : d*(c-2) ≤ (273/100)^2*(a-1)+433/1000-1) :
    (1/a - 1/c)/2 + 2/4096 < 2493/10000 := by
  by_cases big : 2 ≤ c
  · have hh : 0 < (273/100:ℝ)^2 - 1 - 433/1000 := by norm_num
    have line : c ≤ (273/100)^2*a - ((273/100)^2 - 1 - 433/1000) := by
      linarith only [bound,mul_le_mul_of_nonneg_right dl (sub_nonneg.mpr big)]
    have h := SpacedPrismFlags.spaced_width _ _ _ _ (by linarith) ac hh line
    linarith only [h]
  · have step : c-a ≤ 99/100 := by
      linarith only [pa,bound,mul_le_mul_of_nonpos_right du (sub_nonpos.mpr (le_of_not_ge big))]
    have ap : 0 < a := by linarith
    have cp := ap.trans_le ac
    have w : 1/a - 1/c ≤ 99/199 := by
      rw [div_sub_div _ _ ap.ne' cp.ne', div_le_div_iff₀ (mul_pos ap cp) (by norm_num)]
      linarith only [step,mul_le_mul_of_nonneg_right pa cp.le,pa]
    linarith only [w]

#print axioms shifted
#print axioms width
end FivePrismContacts
