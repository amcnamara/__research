import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The prefix can be used for privately chosen numbers of passes up to
a public maximum. We track total occupancy before bounding the entropy. -/
namespace PrivateCubicLength

theorem clipped {F u s k A : ℝ} (hu : 0 ≤ u) (hk : 0 < k)
    (hs : u ≤ s) (hmin : 1 ≤ k * (u+F)) (hmax : k*u ≤ 3)
    (cost : A ≤ 2/k + k*u^2) : A ≤ 5*s + 2*F := by
  have inv : 2/k ≤ 2*(u+F) := by
    apply (div_le_iff₀ hk).mpr
    linear_combination 2*hmin
  have rare := mul_le_mul_of_nonneg_right hmax hu
  linear_combination cost + inv + rare + 5*hs

theorem fixed {k r A : ℝ} (hk : 0 < k)
    (cost : 1/(4*k) + k*r^2/4 ≤ A) : r/2 ≤ A := by
  have pos : 0 < 4*k := by linarith
  have charge : r/2 - k*r^2/4 ≤ 1/(4*k) := by
    apply (le_div_iff₀ pos).mpr
    linear_combination sq_nonneg (1-k*r)
  linarith

end PrivateCubicLength
#print axioms PrivateCubicLength.clipped
#print axioms PrivateCubicLength.fixed
