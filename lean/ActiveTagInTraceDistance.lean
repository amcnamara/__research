import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace ActiveTag

theorem retain {ε p q r : ℝ} (he : 0 < ε) (tag : p = 64 * ε^2)
    (hq : 7/8 ≤ q) (_hr : 0 ≤ r)
    (event : p * (q - r) ≤ ε)
    (coherence : Real.sqrt (p*(1-p)) * (Real.sqrt q - Real.sqrt r) ≤ ε) :
    5/8 ≤ r := by
  have hp : 0 < p := by rw [tag]; positivity
  by_contra! small
  rcases le_total (1/4 : ℝ) p with large|little
  · have eps : 1/16 ≤ ε := by
      by_contra! h
      nlinarith [sq_nonneg ε]
    have pp : 4*ε ≤ p := by nlinarith [mul_le_mul_of_nonneg_left eps he.le]
    nlinarith [mul_lt_mul_of_pos_left small hp, mul_le_mul_of_nonneg_left hq hp.le]
  · have a : 9354/10000 ≤ Real.sqrt q := by
      apply Real.le_sqrt_of_sq_le
      linarith
    have b : Real.sqrt r ≤ 7906/10000 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> linarith
    have c : (692/100)*ε ≤ Real.sqrt (p*(1-p)) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_le_mul_of_nonneg_left little hp.le]
    have e : 1448/10000 ≤ Real.sqrt q - Real.sqrt r := by linarith
    have := mul_le_mul c e (by norm_num) (by positivity)
    nlinarith

open scoped InnerProductSpace

theorem fresh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v w : E} {t N ε : ℝ} (vunit : ‖v‖ = 1) (wunit : ‖w‖ = 1)
    (large : 16*t ≤ N*ε^2) (hN : 0 < N) (he : 0 < ε)
    (defect : 1 - (⟪v,w⟫_ℂ).re ≤ 2*t/N) :
    ‖v-w‖ ≤ ε/2 := by
  have h : 1 - (⟪v,w⟫_ℂ).re ≤ ε^2/8 := by
    apply defect.trans
    apply (div_le_iff₀ hN).mpr
    nlinarith
  have e : ‖v-w‖^2 ≤ (ε/2)^2 := by
    rw [@norm_sub_sq ℂ, vunit, wunit]
    change (1:ℝ)^2 - 2 * (⟪v,w⟫_ℂ).re + 1^2 ≤ (ε/2)^2
    linarith
  nlinarith [norm_nonneg (v-w)]

#print axioms retain
#print axioms fresh
end ActiveTag
