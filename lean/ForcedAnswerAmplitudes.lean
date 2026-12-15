import Mathlib

namespace ForcedAnswerAmplitudes

def beta (a : ℝ) := 2*a^2 + 3*a - 2

/-- The critical point gives an affine relation between the amplitude
difference r and the probability difference r*s, where s is the sum. -/
theorem support (a r s : ℝ) (root : a^3 + 3*a^2 + 2*a - 2 = 0)
    (lo : 1/2 ≤ a) (r0 : -1 ≤ r) (s1 : 1 ≤ s) (circle : s^2 + r^2 = 2) :
    r*s ≤ beta a + (1+beta a)*r := by
  have hb : 0 ≤ beta a := by unfold beta; nlinarith
  rcases le_total r 0 with neg|pos
  · nlinarith only [mul_le_mul_of_nonpos_left s1 neg, mul_nonneg hb
      (show 0 ≤ r+1 by linarith)]
  apply le_of_sq_le_sq _ (by positivity)
  have h : (beta a + (1+beta a)*r)^2 - (r*s)^2 =
      (r-a)^2 * (r^2 + 2*a*r + (1-a-a^2)^2) := by
    unfold beta
    linear_combination (-a^3+2*a^2*r+a^2+3*a*r^2+6*a*r+4*a+r^2-2*r-2)*root
      - r^2*circle
  have hp : 0 ≤ a := by linarith
  rw [← sub_nonneg,h]
  positivity

theorem touches (a : ℝ) (root : a^3 + 3*a^2 + 2*a - 2 = 0) :
    (a^2+2*a)^2+a^2 = 2 ∧ a*(a^2+2*a) - a = beta a*(1+a) := by
  unfold beta
  constructor
  · linear_combination (a+1)*root
  · linear_combination -root

/-- Mix the deterministic wrong answer with the positive amplitude
difference r chosen to give zero mean difference. -/
theorem cancellation (w r s : ℝ) (mix : (1-w)*r=w) :
    ((1-w)*r - w = 0) ∧ ((1-w)*r*s - w = w*(s-1)) := by
  rw [mix]
  constructor <;> ring

/-- Each retained seed has calibration error e and reference length
squared R. The tangent permits averaging without conditioning on success. -/
theorem charged (a e p R y c : ℝ) (p0 : 0 ≤ p) (R0 : 0 ≤ R)
    (y0 : 0 ≤ y) (c0 : 0 ≤ c)
    (fit : ∃ x : ℝ, a-e ≤ x ∧ x^2 ≤ p*R*y) :
    2*c*(a-e) - c^2*(p*R) ≤ y := by
  obtain ⟨x,h,hx⟩ := fit
  have pr := mul_nonneg p0 R0
  rcases pr.eq_or_lt with hz|hz
  · rw [← hz] at hx ⊢
    have nx : x = 0 := by nlinarith
    nlinarith only [nx, y0, mul_le_mul_of_nonneg_left h c0,
      congrArg (fun z => c*z) nx]
  by_contra! bad
  nlinarith only [mul_lt_mul_of_pos_left bad hz, hx, sq_nonneg (x-c*(p*R)),
    mul_le_mul_of_nonneg_left h (mul_nonneg c0 pr)]

#print axioms support
#print axioms touches
#print axioms cancellation
#print axioms charged
end ForcedAnswerAmplitudes
