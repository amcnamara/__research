import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace EndpointRaySteps
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A recovered off-diagonal unit forces both columns of the dilation.
The squared norms p and q include every output outside the original ray. -/
theorem edge {x y : H} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : ‖x‖^2+p = 1) (hy : ‖y‖^2+q = 1)
    (kept : (⟪x,y⟫_ℂ).re = 1) : x = y ∧ p = 0 ∧ q = 0 := by
  have loss : ‖x-y‖^2+p+q = 0 := by
    rw [@norm_sub_sq ℂ]
    change ‖x‖^2 - 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 + p + q = 0
    linarith
  have eq : ‖x-y‖ = 0 := by nlinarith [sq_nonneg ‖x-y‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp eq), by nlinarith, by nlinarith⟩

/-- Propagate the same environment using only the off-diagonal units
that arise from pairs of supported input vectors. -/
theorem along {I : Type*} {E : I → I → Prop} (x : I → H) (p : I → ℝ)
    (pos : ∀ i, 0 ≤ p i) (unit : ∀ i, ‖x i‖^2 + p i = 1)
    (kept : ∀ i j, E i j → (⟪x i, x j⟫_ℂ).re = 1)
    {i j : I} (path : Relation.ReflTransGen E i j) : x i = x j := by
  induction path with
  | refl => rfl
  | @tail a b _ hab ih =>
    exact ih.trans (edge (pos a) (pos b) (unit a) (unit b) (kept a b hab)).1

end EndpointRaySteps
#print axioms EndpointRaySteps.edge
#print axioms EndpointRaySteps.along
