import Mathlib.Tactic

namespace ActivePhasePairs

/-- After normalizing the perturbed vectors the squared cross dot is
    strictly below the squared denominator, even if both old dots were one. -/
theorem strict {a b x y z t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (cap : a ≤ 1) (cap' : b ≤ 1)
    (ht : 0 < t) (hz : 0 ≤ z) (cs : z^2 ≤ x*y) (distinct : 2*z < x+y) :
    (a+t*z+t^2*b)^2 < (1+t*x+t^2)*(1+t*y+t^2) := by
  have first : a+t*z+t^2*b ≤ 1+t*z+t^2 := by
    linarith only [cap, mul_le_mul_of_nonneg_left cap' (sq_nonneg t)]
  have second := pow_le_pow_left₀ (show 0 ≤ a+t*z+t^2*b by positivity) first 2
  have gap : 0 < t*(1+t^2)*(x+y-2*z) :=
    mul_pos (by positivity) (sub_pos.mpr distinct)
  linarith only [second,gap,mul_le_mul_of_nonneg_left cs (sq_nonneg t)]

end ActivePhasePairs

#print axioms ActivePhasePairs.strict
