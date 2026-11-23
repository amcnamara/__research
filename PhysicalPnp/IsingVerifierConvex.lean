import PhysicalPnp.SignedCutConvex
import PhysicalPnp.SignedCutCoverBudget
import PhysicalPnp.IsingDirectionalStability

/-! Every orientation of the actual verifier graph has a two-coordinate
midpoint violation, even when its spin configuration is a global optimum. -/

namespace PhysicalPnp.IsingVerifierConvex

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order)
open IsingPatchLayout (Spin Bond ends)
open IsingImprovement (graph)
open SignedCutConvex (mid impulse unitBox)
open SignedCutCoarea (variation)

theorem patch_simple (neg : IsingPatchNetwork.Cable N→Bool) : SignedCutConvex.Simple (SignedCut.ofPatch neg) where
  distinct e := by
    intro eq
    change (ends e).1=(ends e).2 at eq
    have length := IsingPatchLayout.unit_distance e
    simp [eq,Nat.dist] at length
  unique e f joined := by
    apply IsingPatchLayout.no_parallel
    obtain ⟨a,b⟩|⟨a,b⟩ := joined
    · exact Or.inl (Prod.ext a b)
    · exact Or.inr (Prod.ext a b)

theorem exists_broken (F : Formula d) (x : Spin (order F)→Bool) :
    ∃ e,SignedCut.cost (graph F) x e≠0 := by
  by_contra! allZero
  have emptyCover : SignedCutCoverBudget.CoversBroken (graph F) x ∅ := fun e h => False.elim (h (allZero e))
  have square := SignedCutCoverBudget.square_le F x ∅ emptyCover
  simp at square
  have two : 2≤order F := by
    change 2≤IsingSelectorRecords.n F+2*(IsingSelectorRecords.oldCount F+1)
    omega
  omega

theorem midpoint_violation (F : Formula d) (x : Spin (order F)→Bool) :
    ∃ e : Bond (order F), let i := (ends e).1; let j := (ends e).2
      variation (graph F) x (mid i j) =
        (variation (graph F) x (impulse i)+variation (graph F) x (impulse j))/2+1 := by
  obtain ⟨e,broken⟩ := exists_broken F x
  exact ⟨e,SignedCutConvex.broken_midpoint _ (patch_simple _) x e broken⟩

theorem nonconvex (F : Formula d) (x : Spin (order F)→Bool) :
    ¬ConvexOn ℝ (unitBox (Spin (order F))) (variation (graph F) x) := by
  intro convex
  obtain ⟨e,broken⟩ := exists_broken F x
  exact broken ((SignedCutConvex.simple_convex_iff _ (patch_simple _) x).mp convex e)

theorem standby_nonconvex (F : Formula d) :
    ¬ConvexOn ℝ (unitBox (Spin (order F))) (IsingDirectionalStability.potential F) :=
  nonconvex F (IsingImprovement.reference F)

end PhysicalPnp.IsingVerifierConvex
