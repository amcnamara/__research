import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace WhiteningTheOtherParity

theorem reverse {c h p : ℝ} (budget : 33 + 15*p ≤ 36)
    (holevo : 1-p ≤ h) (feedback : h ≤ 2*c) :
    2/5 ≤ c := by linarith

theorem tangent {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    (k+15)^2 * (k*t / (1+(k-1)*t)) ≤ k*(k-1)+256*k*t := by
  have d : 0 < 1+(k-1)*t := by
    have := sub_nonneg.mpr hk
    positivity
  rw [← mul_div_assoc, div_le_iff₀ d]
  have h := mul_nonneg (mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hk))
    (sq_nonneg (16*t-1))
  linarith only [h]

/-- There are at most f compressed directions per message. Across all
sixteen messages they sum to at most f before whitening. -/
theorem threshold {ι : Type*} (s : Finset ι) (t : ι → ℝ) {r f k : ℝ}
    (hr : 0 < r) (hk : 1 ≤ k) (ht : ∀ i ∈ s, 0 ≤ t i)
    (count : (s.card : ℝ) = 16*f) (room : 6*f ≤ 4*r)
    (before : ∑ i ∈ s, t i ≤ f)
    (after : 16*r ≤ 6*∑ i ∈ s, k*t i / (1+(k-1)*t i)) :
    5 ≤ k := by
  have sm := sum_le_sum (s := s) fun i hi => tangent hk (ht i hi)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, count, ← mul_sum] at sm
  have k0 : 0 ≤ k := by linarith
  have g : 0 ≤ k+15 := by linarith
  have b := mul_le_mul_of_nonneg_left before (show 0 ≤ 256*k by positivity)
  have z := mul_le_mul_of_nonneg_left after (sq_nonneg (k+15))
  have v := mul_le_mul_of_nonneg_left room (show 0 ≤ k*(k+15) by positivity)
  by_contra! lo
  have bad := mul_pos (mul_pos hr (show 0 < k+15 by linarith)) (sub_pos.mpr lo)
  linarith only [z, sm, b, v, bad]

#print axioms reverse
#print axioms tangent
#print axioms threshold
end WhiteningTheOtherParity
