import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! The two sides undo their own operations in one orientation. After
the exchange they use only their own controls and their own references. -/
namespace SplitSignReturn

theorem labels {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (h : ∀ x : G, x + x = 0)
    (L : G →+ G) (A D : G →+ H) (a b d e : G) :
    (a + b + (L e + e) = (a + L e + d) + (b + d + e)) ∧
    (a + L b + (d + L d) = (a + L e + d) + L (b + d + e)) ∧
    A a + D (L b) + A (b + d + (a+b)) + D (a + L b + (a+L e)) =
      A d + D (L e) := by
  have zero (X : G →+ H) (x : G) : X x + X x = 0 := by
    rw [← map_add, h, map_zero]
  refine ⟨?_,?_,?_⟩
  · conv_lhs => rw [← add_zero (a + b + (L e + e)), ← h d]
    abel
  · rw [map_add, map_add]
    conv_lhs => rw [← add_zero (a + L b + (d + L d)), ← h (L e)]
    abel
  · have first : b + d + (a+b) = a+d := by
      calc
        _ = (a+d) + (b+b) := by abel
        _ = a+d := by rw [h, add_zero]
    have next : a + L b + (a+L e) = L b+L e := by
      calc
        _ = L b + L e + (a+a) := by abel
        _ = L b + L e := by rw [h, add_zero]
    rw [first,next,map_add A,map_add D]
    calc
      _ = A d + D (L e) + (A a+A a) + (D (L b)+D (L b)) := by abel
      _ = _ := by rw [zero,zero,add_zero,add_zero]

theorem gain {C r s p q U V : ℝ}
    (initial : 2*U=2+p+q+(r-s))
    (final : 2*V=2+(p+r)+q+s)
    (flow : V-U ≤ 2*C) : s/2 ≤ C := by
  linear_combination initial/4 - final/4 + flow/2

end SplitSignReturn
#print axioms SplitSignReturn.labels
#print axioms SplitSignReturn.gain
