import Mathlib.Tactic

namespace OneBatchForPassiveParity

/-- At one fixed input, x is the actual signed conditional mean and a the
reference signed mean.  The noiseless case is handled separately. -/
theorem twoLabels (x a : ℝ) (ha : -1 < a) (hb : a < 1) :
    ((1+x)/2)^2 / ((1+a)/2) + ((1-x)/2)^2 / ((1-a)/2)
      = 1 + (x-a)^2 / (1-a^2) := by
  have h₁ : 1+a ≠ 0 := by linarith
  have h₂ : 1-a ≠ 0 := by linarith
  have h₃ : 1-a^2 ≠ 0 := by
    rw [show 1-a^2 = (1+a)*(1-a) by ring]
    exact mul_ne_zero h₁ h₂
  field_simp
  ring

/-- Second moment for one selected projection, fixed before all H samples. -/
theorem batchMoment {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (H : ℕ) :
    (∑ x : Fin H → Ω, (∏ i, p (x i))^2 / (∏ i, q (x i))) =
      (∑ w, p w ^ 2 / q w) ^ H := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_pow]

/-- Reserving the true square even when the sign mean tends to one. -/
theorem relativeTail (S a t u : ℝ) (ha : -1 < a) (hb : a < 1)
    (ht : 0 ≤ t) (hS : S + a^2 ≤ 1) (hu : u ≤ t*S) :
    u / (1-a^2) ≤ t := by
  have h : 0 < 1-a^2 := by nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr ha)]
  exact (div_le_iff₀ h).mpr (hu.trans (mul_le_mul_of_nonneg_left (by linarith) ht))

#print axioms twoLabels
#print axioms batchMoment
#print axioms relativeTail
end OneBatchForPassiveParity
