import Mathlib.Tactic

open Finset
namespace ShortCubicChallenge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The same multiplier is used at every seed. It may depend arbitrarily
    on the rectangle and it may have either sign. -/
theorem rectangles (w f c : ι → ℝ) (closed : ι → Prop) [DecidablePred closed]
    (η : ℝ) (hp : 0 ≤ η) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1)
    (hf : ∀ i, |f i| ≤ 1)
    (hc : ∀ i, |c i| ≤ if closed i then 1 else η) :
    |∑ i, w i * f i * c i| ≤ (∑ i, if closed i then w i else 0) + η := by
  calc
    _ ≤ ∑ i, |w i * f i * c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((if closed i then w i else 0) + w i * η) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_mul, abs_of_nonneg (hw i)]
      have hu := mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (hw i))
        (hc i) (abs_nonneg _) (by simpa using hw i)
      rw [mul_one] at hu
      by_cases h : closed i
      · rw [if_pos h, mul_one] at hu
        rw [if_pos h]
        exact hu.trans (le_add_of_nonneg_right (mul_nonneg (hw i) hp))
      · rw [if_neg h] at hu
        rwa [if_neg h, zero_add]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm hp).trans_eq (one_mul _))

/-- Ordered independent seed pairs, diagonals included. The measurement
    product is bounded before taking this scalar character average. -/
theorem pair (p : κ → ℝ) (s : κ → ℝ) (ε : ℝ)
    (hs : |∑ i, p i * s i| ≤ ε) :
    |∑ i, ∑ j, p i * p j * (s i * s j)| ≤ ε^2 := by
  have factor : (∑ i, ∑ j, p i * p j * (s i * s j)) = (∑ i, p i * s i)^2 := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [factor, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hs 2

/-- The linear budget may be m times larger than the budget for the
    squared norm, even though the two terms refer to the same misses. -/
theorem twoBudgets {m M d u₁ u₂ L : ℝ}
    (hp : 0 ≤ M) (hu : 0 ≤ u₂)
    (hL : L ≤ m) (h₁ : u₁ ≤ M) (h₂ : m * u₂ ≤ M)
    (total : M * L ≤ d + 2 * Real.sqrt (d * u₂) + u₁) :
    M * (L - 3) ≤ d := by
  by_cases h : M * m ≤ d
  · exact (mul_le_mul_of_nonneg_left (by linarith : L - 3 ≤ m) hp).trans h
  have hmul : d * u₂ ≤ M^2 := by
    calc
      _ ≤ M * m * u₂ := mul_le_mul_of_nonneg_right (le_of_not_ge h) hu
      _ ≤ _ := by rw [mul_assoc, sq]; exact mul_le_mul_of_nonneg_left h₂ hp
  have root := (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq hp)
  linarith

#print axioms rectangles
#print axioms pair
#print axioms twoBudgets
end ShortCubicChallenge
