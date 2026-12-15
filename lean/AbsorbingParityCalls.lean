import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace AbsorbingParityCalls

/-- The loss p of the absorbing walk is controlled by the active
weight L of the interfering walk, via their overlap loss d. -/
theorem loss (p d L : ℝ) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (sep : p ≤ 2*d) (overlap : d^2 ≤ p*L) :
    p ≤ 4*L := by
  by_contra! bad
  have : 0 ≤ d := by linarith
  nlinarith [mul_self_le_mul_self hp sep, mul_pos (show 0 < p by linarith)
    (sub_pos.mpr bad)]

/-- Split a vector into two parts. The two bounds are applied to
different inputs. The split cost in this application is four
times the quadratic form w of the fixed effect. -/
theorem split (u v distanceSq w : ℝ) (cost : u^2 + v^2 ≤ 4*w)
    (triangle : distanceSq ≤ (u+v)^2) :
    distanceSq ≤ 8*w := by
  nlinarith [sq_nonneg (u-v)]

/-- Cauchy on the signed contribution gives the term a, and
the cheap conditional weight adds at most b squared. -/
theorem collision (a b : ℝ) (hb : 0 ≤ b) (energy : a^2 ≤ a+b^2) :
    a ≤ 1+b := by
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < a+b by linarith)]

#print axioms loss
#print axioms split
#print axioms collision
end AbsorbingParityCalls
