import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Account for incorrect mass on the fitted operation. The actual wrong
mass is zero, so the fitted mass b and the remaining squared change t²
together consume at most the full error e. -/
namespace PinchTheWrongReply

theorem absorb {r a e b t z u v x y score budget slack : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) (split : t^2 ≤ e-b)
    (skew : z ≤ u*x+v*y) (moments : x^2+y^2 ≤ slack)
    (test : score-budget+slack ≤ a*e+2*t*z+r*b) :
    score-budget ≤ (a+u^2+v^2+r)*e := by
  have bi : b ≤ e := by linear_combination split+sq_nonneg t
  have cost := mul_le_mul_of_nonneg_left bi hr
  have rem : t^2 ≤ e := by linear_combination split+hb
  have low := mul_le_mul_of_nonneg_left rem (show 0 ≤ u^2+v^2 by positivity)
  have cross := mul_le_mul_of_nonneg_left skew ht
  linear_combination test+2*cross+moments+sq_nonneg (x-u*t)+sq_nonneg (y-v*t)+cost+low

theorem charge {P δ score budget r a u v m C e : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e) (trigger : (1-δ/4)*P ≤ score)
    (leak : budget ≤ (1-3*δ/4)*P)
    (tilt : score-budget ≤ (a+u^2+v^2+r)*e)
    (coef : a+u^2+v^2 ≤ 131)
    (strip : e ≤ m*C) :
    δ*P/2 ≤ (131+r)*m*C := by
  have price := mul_le_mul_of_nonneg_right coef he
  have step := mul_le_mul_of_nonneg_left strip (show 0 ≤ 131+r by positivity)
  linear_combination trigger+leak+tilt+price+step

end PinchTheWrongReply
#print axioms PinchTheWrongReply.absorb
#print axioms PinchTheWrongReply.charge
