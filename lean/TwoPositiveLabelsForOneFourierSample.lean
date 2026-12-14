import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TwoPositiveLabels

theorem domination (x y u v : ℝ) (hu : u^2 ≤ 3) (hv : v^2 ≤ 3) :
    ((u+x)^2+(v+y)^2)/2 ≤ x^2+y^2+6 := by
  nlinarith [sq_nonneg (u-x), sq_nonneg (v-y)]

theorem opposite (x y : ℝ) : 2*x^2 ≤ (y+x)^2+(y-x)^2 := by
  nlinarith [sq_nonneg y]

theorem reverse_mask (N s mass accepted : ℝ)
    (hn : 0 < N) (hs : 0 ≤ s)
    (padded : (4*(4*N)*(4*N+4*s))*accepted ≥
       4*((N+s)/2)*(N*mass)) : mass/32 ≤ accepted := by
  have pos : 0 < 64*N*(N+s) := by positivity
  have result : 0 ≤ 64*N*(N+s)*(accepted-mass/32) := by
    linarith only [padded]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right result pos)

#print axioms domination
#print axioms opposite
#print axioms reverse_mask
end TwoPositiveLabels
