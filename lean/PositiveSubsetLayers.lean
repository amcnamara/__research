import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Real.Basic

namespace PositiveSubsetLayers
open Finset
variable {α : Type*} [DecidableEq α]

/-- Lower-order inclusion rows cannot couple a higher harmonic
    subset layer to a smaller success count. -/
theorem annihilate (T : Finset α) (X : Finset (Finset α)) (w f : Finset α → ℝ)
    (zero : ∀ B ⊆ T, ∑ S ∈ X with B ⊆ S, w S = 0) :
    ∑ S ∈ X, w S * f (S ∩ T) = 0 := by
  induction T using Finset.induction_on generalizing X f with
  | empty =>
    have hz : ∑ S ∈ X, w S = 0 := by simpa using zero ∅ (Subset.refl _)
    simp [← sum_mul, hz]
  | @insert a T _ ih =>
    have hz : ∀ B ⊆ T, ∑ S ∈ X with B ⊆ S, w S = 0 :=
      fun _ hb => zero _ (hb.trans (subset_insert _ _))
    have ha : ∀ B ⊆ T, ∑ S ∈ X.filter (fun S => a ∈ S) with B ⊆ S, w S = 0 := by
      intro B hb
      simpa [filter_filter, insert_subset_iff] using zero (insert a B) (Finset.insert_subset_insert a hb)
    have sum₀ := ih X f hz
    have sum₁ := ih (X.filter (fun S => a ∈ S)) (fun D => f (insert a D) - f D) ha
    rw [sum_filter] at sum₁
    have join := congrArg₂ (· + ·) sum₀ sum₁
    dsimp only at join
    rw [add_zero, ← sum_add_distrib] at join
    refine Eq.trans ?_ join
    refine sum_congr rfl fun S _ => ?_
    by_cases h : a ∈ S
    · rw [if_pos h, inter_insert_of_mem h, mul_sub, add_sub_cancel]
    rw [if_neg h, inter_insert_of_not_mem h, add_zero]

/-- For an equal-size column T and one auxiliary set D ⊆ T,
    every proper intersection gives zero. Only D=T contributes.
    The finite family may contain fewer sets than the full slice. -/
theorem diagonal (T : Finset α) (X : Finset (Finset α)) (w : Finset α → ℝ)
    (same : ∀ S ∈ X, S.card = T.card)
    (zero : ∀ B ⊂ T, ∑ S ∈ X with B ⊆ S, w S = 0)
    (D : Finset α) (hd : D ⊆ T) :
    (∑ S ∈ X with D ⊆ S, w S) = if D = T ∧ T ∈ X then w T else 0 := by
  by_cases eq : D = T
  · subst D
    have ea : X.filter (fun S => T ⊆ S) = X.filter (fun S => S = T) := by
      refine filter_congr fun S hS => ?_
      exact ⟨fun h => (eq_of_subset_of_card_le h (same _ hS).le).symm,
        fun h => h.symm ▸ Subset.refl _⟩
    simp [ea, sum_filter]
  simp [zero D (Finset.ssubset_iff_subset_ne.mpr ⟨hd, eq⟩), eq]

#print axioms annihilate
#print axioms diagonal
end PositiveSubsetLayers
