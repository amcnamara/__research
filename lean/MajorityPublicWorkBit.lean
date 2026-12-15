import Mathlib

/-! The first bit is prescribed before the fresh verified attempt.
Amounts refer to the raw expectation over all seed and fallback events. -/
namespace MajorityPublicWorkBit

theorem squaredThreshold (x : ℝ) (hx : 0 ≤ x) :
    1 / 4 ≤ x ^ 2 ↔ 1 / 2 ≤ x := by
  rw [show (1:ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sq_le_sq₀ (by norm_num) hx]

/-- The lone selected sector suffices, charging failures as zero. -/
theorem raw (x : ℝ) (hx : 1 / 2 ≤ x) (ux : x ≤ 1) :
    1 / 2 ≤ x * (1 - (1-x) * (1-2*x)^2) := by
  have b : x * (1-x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have e := mul_le_mul_of_nonneg_right b (sq_nonneg (1-2*x))
  nlinarith only [e, hx, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ux)]

/-- Any canonical fallback preserves the half threshold. -/
theorem withFallback (x : ℝ) (hx : 1 / 2 ≤ x) (ux : x ≤ 1) :
    1 / 2 ≤ x - x * (1-x)^2 * (1-2*x)^2 := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr ux))
    (sq_nonneg (1-2*x))
  nlinarith only [h, raw x hx ux]

/-- No information at all is needed for the averaged quarter guarantee. -/
theorem average (x : ℝ) :
    1 / 4 ≤ (x^2 + (1-x)^2) / 2 := by
  nlinarith [sq_nonneg (2*x-1)]

/-- Four equally large arms, with two actual counts and one deficient arm. -/
theorem perturb (a k : ℤ) :
    (4 * k < 2 * a + 2 * k - 1 ↔ k < a) ∧
    4 * k ≠ 2 * a + 2 * k - 1 := by
  omega

#print axioms squaredThreshold
#print axioms raw
#print axioms withFallback
#print axioms average
#print axioms perturb
end MajorityPublicWorkBit
