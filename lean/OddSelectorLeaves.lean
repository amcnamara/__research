import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/- The row lower bound for disjoint odd prefix indicators. Distinct
   children fix different records of the same block. The diagonal
   pairing is the parity of the prefix itself, hence one. -/
namespace OddSelectorLeaves

theorem independent_leaves {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {X : Type*} [Fintype X] [DecidableEq X] (B : V →ₗ[F] V →ₗ[F] F) (p : X → V)
    (h : ∀ i j, B (p i) (p j) = if i = j then 1 else 0) :
    LinearIndependent F (fun i => B (p i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have := congrArg (fun φ : V →ₗ[F] F => φ (p i)) hw
  simpa [LinearMap.sum_apply, h] using this

-- Apply to the finite-dimensional row space, with the test functionals
-- obtained by restricting the corresponding column evaluations.
theorem count {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    [Module.Finite F R] {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → R) (read : X → R →ₗ[F] F)
    (h : ∀ i j, read i (p j) = if i = j then 1 else 0) :
    Fintype.card X ≤ Module.finrank F R := by
  have hi : LinearIndependent F p := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    simpa [map_sum, h] using congrArg (read i) hw
  exact hi.fintype_card_le_finrank

#print axioms independent_leaves
#print axioms count

end OddSelectorLeaves
