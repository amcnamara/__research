import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace RetainedHashInformation

open Real

/-- One spectral outcome, using natural units. The linear corrections
sum to zero for two probability laws. -/
theorem duality {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (t : ℝ) :
    p*t - q*(exp t - 1) ≤ p * log (p/q) - p + q := by
  rcases hp.eq_or_lt with h|h
  · subst p
    nlinarith [mul_pos hq (exp_pos t)]
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (t - log (p/q))) hp
  rw [exp_sub, exp_log (div_pos h hq), div_div_eq_mul_div,
      div_mul_cancel₀ _ h.ne'] at a
  linarith

theorem threshold {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hk : 1 < k) :
    (p-k*q)*log k ≤ p * log (p/q) - p + q := by
  have h : 0 < k := by linarith
  have t := duality hp hq (log k)
  rw [exp_log h] at t
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-(log k))) h.le
  rw [exp_neg, exp_log h, inv_mul_cancel₀ h.ne'] at a
  nlinarith only [t, mul_le_mul_of_nonneg_right a hq.le]

/-- Apply the duality to a signed score on each outcome. -/
theorem tilted {ι : Type} (s : Finset ι) (p q score : ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (same : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (quad : ∀ i ∈ s, exp (t*score i) - 1 ≤
        t*score i + (exp t - 1 - t)*(score i)^2) :
    t * (∑ i ∈ s, (p i-q i)*score i) -
       (exp t - 1 - t) * (∑ i ∈ s, q i*(score i)^2) ≤
       ∑ i ∈ s, p i * log (p i/q i) := by
  have h := Finset.sum_le_sum (s := s) (f := fun i =>
      t*((p i-q i)*score i) - (exp t-1-t)*(q i*(score i)^2))
      (g := fun i => p i * log (p i/q i) - p i + q i)
      (fun i hi => by
        nlinarith only [duality (hp i hi) (hq i hi) (t*score i),
          mul_le_mul_of_nonneg_left (quad i hi) (hq i hi).le])
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, same, sub_add_cancel] at h
  exact h

#print axioms duality
#print axioms threshold
#print axioms tilted
end RetainedHashInformation
