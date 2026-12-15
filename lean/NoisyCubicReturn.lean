import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The opposed mixtures have the same binary entropy term. The
conditional entropies at their two weights satisfy a chord inequality. -/
namespace NoisyCubicReturn

theorem opposite {a b f g A B H r : ℝ} (ha : 1/2 ≤ a) (hab : a+b=1)
    (chord : b*f ≤ a*g) (bit : f ≤ 1)
    (initial : A = H+b*r-g) (final : B = H+a*r-f) :
    (a-b)*(r-2) ≤ B-A := by
  have hd : 0 ≤ a-b := by linarith
  have h1 := mul_le_mul_of_nonneg_left bit hd
  have h2 := mul_le_mul_of_nonneg_left ha hd
  apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
  rw [initial,final]
  linear_combination chord+h1+2*h2

theorem selected {r l s D C I0 I1 : ℝ}
    (rank : r ≤ l) (prob : s ≤ 1)
    (initial : I0 ≤ 1+(1-s)*r)
    (final : s*r-1-D ≤ I1)
    (flow : I1-I0 ≤ 2*C) :
    (2*s-1)*l-2-D-(l-r) ≤ 2*C := by
  have cross := mul_nonneg (sub_nonneg.mpr rank) (sub_nonneg.mpr prob)
  linear_combination initial+final+flow+2*cross

end NoisyCubicReturn
#print axioms NoisyCubicReturn.opposite
#print axioms NoisyCubicReturn.selected
