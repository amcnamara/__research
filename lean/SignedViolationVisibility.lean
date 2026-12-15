import Mathlib

/-! Scalar overlap estimate for a signed clause report.
The spectral support test and the two generating functions are hypotheses. -/
namespace SignedViolationVisibility
open Finset
variable {X S : Type*} [Fintype X] [Fintype S]

theorem overlap (p : X → S → ℝ) (a : X → ℕ) (w : S → ℕ)
    (pos : ∀ x s, 0 ≤ p x s) (visible : ∀ x s, p x s ≠ 0 → w s ≤ a x)
    (t : ℝ) (ht : 1 ≤ t) :
    (∑ s, Real.sqrt (∑ x, p x s)) ^ 2 ≤
      (∑ x, (∑ s, p x s) * t ^ a x) * ∑ s, (t ^ w s)⁻¹ := by
  have tp : 0 < t := by linarith
  have bound : ∑ s, (∑ x, p x s) * t ^ w s ≤
      ∑ x, (∑ s, p x s) * t ^ a x := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_le_sum fun x _ => sum_le_sum fun s _ => ?_
    by_cases h : p x s = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (visible x s h)) (pos x s)
  have nonneg (s : S) : 0 ≤ ∑ x, p x s := sum_nonneg fun x _ => pos x s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound
    (sum_nonneg fun _ _ => by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun s _ => mul_nonneg (nonneg s) (by positivity)
  · exact fun _ _ => by positivity
  intro s _
  rw [Real.sq_sqrt (nonneg s), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem twoRows (p : X → S → ℝ) (a : X → ℕ) (w : S → ℕ) (r : ℕ)
    (pos : ∀ x s, 0 ≤ p x s) (visible : ∀ x s, p x s ≠ 0 → w s ≤ a x)
    (trigger : ∀ t : ℝ, (∑ x, (∑ s, p x s) * t ^ a x) = ((9 + 7*t)/16)^r)
    (labels : ∀ t : ℝ, (∑ s, (t ^ w s)⁻¹) = (1 + t⁻¹)^r) :
    (∑ s, Real.sqrt (∑ x, p x s)) ^ 2 / 2^r ≤ ((8 + 3 * Real.sqrt 7)/16)^r := by
  let u := Real.sqrt 7
  have hu : 0 < u := by unfold u; positivity
  have eq : u ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h := overlap p a w pos visible (3/u)
    (by rw [le_div_iff₀ hu]; nlinarith)
  rw [trigger, labels, ← mul_pow] at h
  refine le_trans (div_le_div_of_nonneg_right h (by positivity)) ?_
  rw [← div_pow]
  change _ ≤ ((8 + 3*u)/16)^r
  have ratio : ((9+7*(3/u))/16) * (1+(3/u)⁻¹)/2 = (8+3*u)/16 := by
    field_simp
    nlinarith
  exact (congrArg (· ^ r) ratio).le

#print axioms overlap
#print axioms twoRows
end SignedViolationVisibility
