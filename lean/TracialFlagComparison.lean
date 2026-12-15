import Mathlib.Tactic

/- Algebraic and scalar pieces of the tracial limit for two synchronized lists. -/
namespace TracialFlagComparison

/-- Moving a single odd letter around the trace exchanges the two flags. -/
theorem central {A : Type*} [Ring A] (τ : A → ℝ)
    (cyclic : ∀ x y, τ (x * y) = τ (y * x))
    (z p q h : A) (comm : z * h = h * z) (odd : p * h = h * q) :
    τ (z * p * h ^ 2) = τ (z * q * h ^ 2) := by
  calc
    τ (z * p * h ^ 2) = τ (h * (z * q * h)) := by
      rw [pow_two, ← mul_assoc, mul_assoc z p h, odd, ← mul_assoc z h q, comm,
        mul_assoc h z q, mul_assoc h (z * q) h]
    _ = τ (z * q * h ^ 2) := by rw [cyclic h, pow_two, mul_assoc]

theorem equalWeights (p q : ℝ)
    (approx : ∀ ε > (0 : ℝ), ∃ b, |p-b| ≤ ε ∧ |q-b| ≤ ε) : p = q := by
  by_contra hpq
  have h := abs_pos.mpr (sub_ne_zero.mpr hpq)
  obtain ⟨b, h₁, h₂⟩ := approx (|p-q|/4) (by positivity)
  have hu : |p-q| ≤ |p-b| + |q-b| := by
    rw [abs_sub_comm q b]
    exact abs_sub_le p b q
  linarith

theorem clippedLoss (t r : ℝ) (hr : 0 < r) :
    t^2 - min (t^2) (r^2) ≤ t^4 / r^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  rcases le_total (t^2) (r^2) with h | h
  · rw [min_eq_left h, sub_self, zero_mul]
    positivity
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t), sq_nonneg (r^2)]

/-- The rational contraction preserves a near isometry on its input flag. -/
theorem rational (t : ℝ) :
    0 ≤ 1 - (2*t/(1+t^2))^2 ∧
    1 - (2*t/(1+t^2))^2 ≤ (1-t^2)^2 := by
  have e : 1 - (2*t/(1+t^2))^2 = (1-t^2)^2/(1+t^2)^2 := by
    field_simp
    ring
  rw [e]
  exact ⟨by positivity, div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (t^2)])⟩

theorem fourth (a cross diag : ℝ) (ha : 0 ≤ a) (hc : cross^2 ≤ a^2)
    (hd : 0 ≤ diag) : 2*a + cross - 2*diag ≤ 3*a := by
  nlinarith

end TracialFlagComparison
