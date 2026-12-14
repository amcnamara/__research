import Mathlib.Tactic

namespace ScopeRankAfterIdentifyingAffineConstraints

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- The dimension gained by collecting constraints supported in A
    only after taking a sum is bounded by the rank loss modulo A. -/
theorem scopeRank (S : Finset ι) (g : ι → Submodule K V) (A : Submodule K V) :
    finrank K (⨆ i ∈ S, g i : Submodule K V) + ∑ i ∈ S, finrank K (g i ⊓ A : Submodule K V) ≤
      finrank K (⨆ i ∈ S, g i ⊓ A : Submodule K V) + ∑ i ∈ S, finrank K (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact Submodule.finrank_mono (iSup₂_le fun _ h => by simp at h)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.iSup_insert, Finset.iSup_insert]
    have hle : (⨆ j ∈ S, g j ⊓ A) ≤ (⨆ j ∈ S, g j) := by
      exact iSup₂_mono (fun _ _ => inf_le_left)
    have hmeet := Submodule.finrank_mono (inf_le_inf
      (show (g i ⊓ A) ≤ g i from inf_le_left) hle)
    have ht := Submodule.finrank_sup_add_finrank_inf_eq (g i) (⨆ j ∈ S, g j)
    have ha := Submodule.finrank_sup_add_finrank_inf_eq (g i ⊓ A) (⨆ j ∈ S, g j ⊓ A)
    omega

/-- Rank accounting in the search. Each dropped projected dimension
    costs two vertices. Each added affine constraint on at most three
    positions removes one degree of freedom from the vertex budget. -/
theorem budget (k r d t free kept : ℕ)
    (loss : d + t ≤ r)
    (paid : free + kept + t ≤ k + 3*t)
    (other : ℕ) (extra : other ≤ 2*d) :
    free + (kept + other) ≤ k + 2*r := by
  omega

#print axioms scopeRank
#print axioms budget

end ScopeRankAfterIdentifyingAffineConstraints
