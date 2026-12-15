import Mathlib

/-! No spectral gap in the work covariance is needed in these budgets. -/
namespace SampledWorkProjection
open Complex

/-- Missed-mass guarantee from comparing four capture values. -/
theorem capture (old sample best retained final e h : ℝ)
    (known : 1-old ≤ h) (uniform1 : old ≤ sample+e^2/32)
    (maximal : sample ≤ best)
    (noisy : best ≤ retained+e^2/16)
    (uniform2 : retained ≤ final+e^2/32) :
    1-final ≤ h+e^2/8 := by
  linarith

/-- Unit phase matching the shifted overlap, including any phase at zero. -/
theorem shifted (z d u : ℂ) (unit : ‖u‖ = 1)
    (matchd : (star (z+d)*u).re = ‖z+d‖) :
    ‖z‖ - 2*‖d‖ ≤ (star z*u).re := by
  rw [star_add,add_mul,add_re] at matchd
  have upper := (le_abs_self (star d*u).re).trans (abs_re_le_norm _)
  rw [norm_mul,norm_star,unit,mul_one] at upper
  have low := norm_sub_le (z+d) d
  rw [add_sub_cancel_right] at low
  linarith

/-- Here v is the radial first moment divided by the spherical constant. -/
theorem averaged (t v q : ℝ) (ht : t ≤ 1) (h0 : 0 ≤ t)
    (hv : v^2 ≤ 1) (overlap : t-q ≤ t*v) :
    1 + v^2 - 2*t*v ≤ 2*(1-t^2)+2*q := by
  nlinarith

theorem totalError (e h loss : ℝ)
    (gram : 1-loss ≤ h+e^2/8) :
    2*(1-loss)+2*(e^2/8) ≤ 2*h+e^2/2 := by
  linarith

theorem direction (e t b d : ℝ) (e0 : 0 ≤ e) (t0 : 0 ≤ t)
    (bnd : b ≤ e^2/1024)
    (gate : t ≤ e/4) (dist : d^2 ≤ t^2+4*b) : d ≤ e/2 := by
  have high := pow_le_pow_left₀ t0 gate 2
  nlinarith

theorem margin (x z : ℝ) (hx : 0 ≤ x) (hz : z^2 ≤ 2*(x^2/16)) :
    x/2 ≤ x-z-2*(x/16) := by
  nlinarith

theorem verified (p c r x z : ℝ) (hx : 0 ≤ x) (hp : x^2=p)
    (hz : z^2 ≤ 2*(p/16)) (hr : 0 < r) (hc : 1 ≤ 2*r*c^2) :
    3*p/(32*r) ≤ 3/4*c^2*(x-z-2*(x/16))^2 := by
  have good := margin x z hx (by rwa [hp])
  have m := pow_le_pow_left₀ (by positivity) good 2
  rw [div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left m (show 0 ≤ 2*r*c^2 by positivity)
  have b := mul_le_mul_of_nonneg_left hc (sq_nonneg (x/2))
  linarith

#print axioms capture
#print axioms shifted
#print axioms averaged
#print axioms totalError
#print axioms direction
#print axioms margin
#print axioms verified
end SampledWorkProjection
