import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite score bound for a signed approximation to a probability density.
The external L²/L¹ inequality enters explicitly as a hypothesis on g.
-/

namespace LateParityJointScore
open Real Finset
variable {ι : Type*} [Fintype ι]

/-- Squared error at most one suffices. No positivity of the truncated law. -/
theorem density (w f g : ι → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hf : ∀ i, 0 ≤ f i) (hf1 : ∑ i, w i * f i = 1)
    (tail : ∑ i, w i * (f i - g i)^2 ≤ 1)
    (low : ∑ i, w i * g i^2 ≤ exp (2*d) * (∑ i, w i * |g i|)^2) :
    ∑ i, w i * f i^2 ≤ 10 * exp (2*d) := by
  have lo : 0 ≤ ∑ i, w i * |g i| :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
  have hi : ∑ i, w i * |g i| ≤ 2 := by
    calc
      _ ≤ ∑ i, (w i * f i + w i * (f i - g i)^2 / 2 + w i / 2) := by
        apply sum_le_sum
        intro i _
        have hh : |g i| ≤ f i + (f i - g i)^2 / 2 + 1 / 2 := by
          apply abs_le.mpr
          constructor
          · nlinarith [hf i, sq_nonneg (f i - g i - 1)]
          · nlinarith [sq_nonneg (f i - g i + 1)]
        convert mul_le_mul_of_nonneg_left hh (hw i) using 1
        ring
      _ ≤ 2 := by
        simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, hw1, hf1]
        linarith
  have hg : ∑ i, w i * g i^2 ≤ exp (2*d) * 4 :=
    low.trans (mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le)
  calc
    _ ≤ ∑ i, (2 * (w i * g i^2) + 2 * (w i * (f i - g i)^2)) := by
      refine sum_le_sum fun i _ => ?_
      nlinarith [mul_nonneg (hw i) (sq_nonneg (f i - 2*g i))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [add_one_le_exp (2*d)]

/-- The reference law is subgaussian at the single required parameter.
    The sampled law may correlate every coordinate. -/
theorem score (w f g s : ι → ℝ) (n d β : ℝ) (hd : 0 ≤ d)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hf : ∀ i, 0 ≤ f i) (hf1 : ∑ i, w i * f i = 1)
    (tail : ∑ i, w i * (f i - g i)^2 ≤ 1)
    (low : ∑ i, w i * g i^2 ≤ exp (2*d) * (∑ i, w i * |g i|)^2)
    (mgf : ∑ i, w i * exp (β * s i) ≤ exp (n * β^2 / 2))
    (mean : ∑ i, w i * f i * s i = n * β) :
    n * β^2 ≤ 4*d + 2*log 10 := by
  let t := n * β^2 / 2
  have lower : exp t ≤ ∑ i, w i * f i * exp (β * s i / 2) := by
    calc
      _ = ∑ i, ((w i * f i * s i) * (β / 2) + (w i * f i) * (1-t)) * exp t := by
        rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, mean, hf1]
        dsimp [t]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (β * s i / 2 - t))
            (mul_nonneg (mul_nonneg (hw i) (hf i)) (exp_pos t).le)
        rw [mul_assoc (w i * f i) (exp t) (exp _), ← exp_add,
          show t + (β * s i / 2 - t) = β * s i / 2 by ring] at hh
        exact le_trans (le_of_eq (by ring)) hh
  have cs : (∑ i, w i * f i * exp (β * s i / 2))^2 ≤
      (∑ i, w i * f i^2) * ∑ i, w i * exp (β * s i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    · exact fun i _ => mul_nonneg (hw i) (exp_pos _).le
    · intro i _
      rw [mul_pow, sq (exp _), ← exp_add, add_halves]
      ring
  have top : exp (t+t) ≤ exp (log 10 + 2*d + t) := by
    rw [exp_add, ← sq, exp_add, exp_add, exp_log (by norm_num : (0:ℝ) < 10)]
    exact (pow_le_pow_left₀ (exp_pos _).le lower 2).trans
      (cs.trans (mul_le_mul (density w f g d hd hw hw1 hf hf1 tail low) mgf
        (sum_nonneg fun i _ => mul_nonneg (hw i) (exp_pos _).le)
        (mul_nonneg (by norm_num) (exp_pos _).le)))
  have htop := exp_le_exp.mp top
  dsimp [t] at htop
  linarith

end LateParityJointScore
#print axioms LateParityJointScore.density
#print axioms LateParityJointScore.score
