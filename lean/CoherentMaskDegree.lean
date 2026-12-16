import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The disk substitution for the contact cost of a signed public mask.
The analytic input and the exponential bound on the scaled propagator
are hypotheses. The bounds below also apply to complex operator spaces.
-/

open Complex Real Metric
open scoped NNReal

namespace CoherentMaskDegree

noncomputable def argAt (a : ℝ) (w : ℂ) : ℂ := 2*a*w / (1+w^2)
noncomputable def penalty (a : ℝ) (w : ℂ) : ℂ := a*(1-w^2) / (1+w^2)

theorem tilt (w : ℂ) (hw : ‖w‖ ≤ 1) (a : ℝ) (ha : 0 ≤ a) :
    |(argAt a w).im| ≤ (penalty a w).re := by
  let d := normSq (1+w^2)
  have h : 0 ≤ d := normSq_nonneg _
  have y : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    nlinarith [sq_norm_sub_sq_re w, norm_nonneg w]
  have hp : 0 ≤ a * (1 - (w.re ^ 2 + w.im ^ 2)) := mul_nonneg ha (by linarith)
  have u : (argAt a w).im = a*(1-(w.re^2+w.im^2))*(2*w.im) / d := by
    rw [argAt, div_im]
    change _ / d - _ / d = _
    simp only [← sub_div, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re,
      one_im, re_ofNat, im_ofNat, sq]
    ring
  have v : (penalty a w).re = a*(1-(w.re^2+w.im^2))*(1+(w.re^2+w.im^2)) / d := by
    rw [penalty, div_re]
    change _ / d + _ / d = _
    simp only [← add_div, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im,
      add_re, add_im, one_re, one_im, sq]
    ring
  rw [u, v, abs_div, abs_of_nonneg h, abs_mul, abs_of_nonneg hp]
  apply div_le_div_of_nonneg_right _ h
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by nlinarith [sq_nonneg (w.im+1)], by nlinarith [sq_nonneg (w.im-1)]⟩) hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def damp (f : ℂ → E) (a k : ℝ) (w : ℂ) : E :=
  Complex.exp (-k * penalty a w) • f (argAt a w)

theorem unit (f : ℂ → E) (a k : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hf : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (k * |z.im|))
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖damp f a k w‖ ≤ 1 := by
  rw [damp, norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hf _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im]
  linarith only [mul_le_mul_of_nonneg_left (tilt w hw a ha) hk]

theorem estimate (f : ℂ → E) {R : ℝ} (hR : 0 < R)
    (hf : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ 1) (n : ℕ) (w : ℂ) :
    ‖cauchyPowerSeries f 0 R n (fun _ => w)‖ ≤ (‖w‖ / R)^n := by
  rw [cauchyPowerSeries_apply, norm_smul, norm_inv]
  have h : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg, Real.pi_pos.le]
  rw [h]
  refine (mul_le_mul_of_nonneg_left
    (circleIntegral.norm_integral_le_of_norm_le_const hR.le
      (C := (‖w‖ / R)^n * R⁻¹) ?_) (by positivity)).trans ?_
  · intro z hz
    have hz' : ‖z - 0‖ = R := by rw [← dist_eq_norm]; exact hz
    rw [norm_smul, norm_smul, norm_pow, norm_div, norm_inv, hz', ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (hf z hz)
  · apply le_of_eq
    field_simp [Real.pi_ne_zero]
    ring

theorem cut [CompleteSpace E] (f : ℂ → E) {R : ℝ≥0} (hR : 0 < R)
    (hf : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ 1)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) (w : ℂ) (hw : ‖w‖ < R) (n : ℕ) :
    ‖(∑ j ∈ Finset.range n, cauchyPowerSeries f 0 R j (fun _ => w)) - f w‖ ≤
      (‖w‖ / R)^n / (1 - ‖w‖ / R) := by
  have hr : (0 : ℝ) < R := hR
  have h := (hd.hasFPowerSeriesOnBall hR).hasSum
    (y := w) (by rw [Metric.emetric_ball_nnreal, mem_ball_zero_iff]; exact hw)
  rw [zero_add] at h
  simpa only [one_mul] using norm_sub_le_of_geometric_bound_of_hasSum
    (C := 1) ((div_lt_one hr).2 hw) (fun j => by rw [one_mul]; exact estimate f hr hf j w)
    h n

#print axioms tilt
#print axioms unit
#print axioms estimate
#print axioms cut
end CoherentMaskDegree
