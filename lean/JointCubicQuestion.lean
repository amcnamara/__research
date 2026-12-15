import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Compare two root masses without normalizing the reported signs.
The scores can have either sign. The supplied moments use natural units. -/
namespace JointCubicQuestion

theorem single (u c w t : ℝ) (small : 1/2 ≤ 1+t*w) :
    t*(u^2*w) ≤ (u-c)^2+t*(c^2*w)+2*t^2*(u^2*w^2) := by
  have h := mul_le_mul_of_nonneg_right small (sq_nonneg (u-c))
  linear_combination h + (1/2)*sq_nonneg (u-c-2*t*w*u)

theorem deficit {u v c d w z a P : ℝ} (ha : 0 ≤ a)
    (sw : 1/2 ≤ 1+a/8*w) (sz : 1/2 ≤ 1+a/8*z)
    (first : (1-a/8)*P ≤ u^2*w+v^2*z)
    (second : u^2*w^2+v^2*z^2 ≤ 2*P)
    (tilt : c^2*w+d^2*z ≤ (1-a+a/16)*P) :
    5*a^2*P/128 ≤ (u-c)^2+(v-d)^2 := by
  have hu := single u c w (a/8) sw
  have hv := single v d z (a/8) sz
  have hf := mul_le_mul_of_nonneg_left first (show 0 ≤ a/8 by positivity)
  have hs := mul_le_mul_of_nonneg_left second (show 0 ≤ 2*(a/8)^2 by positivity)
  have ht := mul_le_mul_of_nonneg_left tilt (show 0 ≤ a/8 by positivity)
  linear_combination hu + hv + hf + hs + ht

end JointCubicQuestion
#print axioms JointCubicQuestion.single
#print axioms JointCubicQuestion.deficit
