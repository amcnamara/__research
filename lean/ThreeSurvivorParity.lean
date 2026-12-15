import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ThreeSurvivorParity

/-- Two partner indicators b,c and equality of their residuals e.
The excluded diagonal of the selector sum includes the zero pair once. -/
def independent (b c e t : ℝ) := b*c - t*(b+c+e) + 2*t^2

theorem single (b c e t : ℝ) :
    (1-t/2)^2 + (1-t/2)*(2*t-b-c)/2 + t*(e-t)/4 +
        independent b c e t/4 = (1-b/2)*(1-c/2) := by
  unfold independent
  ring

/-- On the shifted triple-tag event, equality of either two residuals
is equivalent to vanishing of the third. -/
theorem triple (a b c t : ℝ) :
    t^2 + t*((a-t)+(b-t)+(c-t)) + independent b c a t = b*c := by
  unfold independent
  ring

theorem agree (x : ℝ) (hx : x*x = 1) :
    (x+x+x+x*x*x)/4 = x := by
  rw [hx]
  ring

theorem disagree (x y : ℝ) (hx : x*x = 1) :
    (x+(-x)+y+x*(-x)*y)/4 = 0 := by
  rw [mul_neg, hx]
  ring

/-- The averages here are over three first tags, one triple,
six ordered partners, six even partners and four rank-two directions. -/
theorem heavy (p a b c d e z : ℝ)
    (hp : p ≤ 3*a+b/4+6*c/2+6*d/4+4*e/4)
    (ha : a ≤ z) (hb : b ≤ z) (hc : c ≤ z) (hd : d ≤ z) (he : e ≤ z) :
    4*p/35 ≤ z := by linarith

#print axioms single
#print axioms triple
#print axioms agree
#print axioms disagree
#print axioms heavy
end ThreeSurvivorParity
