import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

open scoped InnerProductSpace

/-! Move through an ordered family of variable wire subspaces with an
    unnormalized, commuting final record. The projections may repeat. -/
namespace CommutingWireReadout

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

noncomputable def cut (S : Submodule 𝕜 E) [S.HasOrthogonalProjection] : E →ₗ[𝕜] E :=
  S.subtype.comp S.orthogonalProjection.toLinearMap

private theorem step (S : Submodule 𝕜 E) [S.HasOrthogonalProjection] (x y : E) :
    ‖x - cut S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + ‖x - cut S x‖ ^ 2 := by
  let P := cut S
  have pid : P (P y) = P y := by
    change (S.orthogonalProjection (S.orthogonalProjection y : E) : E) = _
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    rfl
  have h (z : E) : ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 := by
    have ht : z - P z = (Sᗮ.orthogonalProjection z : E) := by
      apply sub_eq_of_eq_add
      rw [add_comm]
      exact (Submodule.orthogonalProjection_add_orthogonalProjection_orthogonal S z).symm
    rw [ht]
    exact Submodule.norm_sq_eq_add_norm_sq_projection z S
  have h1 : P (x - P y) = P (x-y) := by rw [map_sub, pid, map_sub]
  have h2 : x - P y - P (x - P y) = x - P x := by rw [map_sub, pid]; abel
  change ‖x - P y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + ‖x - P x‖ ^ 2
  calc
    _ = ‖P (x - y)‖ ^ 2 + ‖x - P x‖ ^ 2 := by
      have d := h (x - P y)
      rwa [h2, h1] at d
    _ ≤ _ := by nlinarith [h (x-y), sq_nonneg ‖x - y - P (x-y)‖]

/-- The cost of each projector is evaluated on the original vector x.
    The readout F may depend on the record, and y may be subnormalized. -/
theorem ordered {ι : Type*} (S : ι → Submodule 𝕜 E)
    [∀ i, (S i).HasOrthogonalProjection] (F : E →ₗ[𝕜] E)
    (comm : ∀ i v, F (cut (S i) v) = cut (S i) (F v))
    (x y : E) (w : List ι) :
    ‖F (x - w.foldl (fun z i => cut (S i) z) y)‖ ^ 2 ≤
      ‖F (x-y)‖ ^ 2 + (w.map (fun i => ‖F (x - cut (S i) x)‖ ^ 2)).sum := by
  induction w generalizing y with
  | nil => simp
  | cons i w ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have t : ‖F (x - cut (S i) y)‖ ^ 2 ≤
        ‖F (x-y)‖ ^ 2 + ‖F (x - cut (S i) x)‖ ^ 2 := by
      simp only [map_sub, comm]
      exact step (S i) (F x) (F y)
    refine (ih (cut (S i) y)).trans ?_
    rw [← add_assoc]
    exact add_le_add t le_rfl

#print axioms ordered
end CommutingWireReadout
