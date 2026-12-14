import Mathlib.Tactic

namespace CommonSupportInScatteredOldMeasurements

variable {I J A F G : Type*} [Field F] [Field G]

/-- Adjusted representatives with the old constant still meet in at
    least one original physical coordinate. -/
theorem overlap (L : Submodule F (I → F)) (M : Submodule G (I → G))
    (positions : I → J)
    (common : ∀ u ∈ L, ∀ v ∈ M, ∃ i, u i = 0 ∧ v i = 0)
    (h : I → F) (g : I → G)
    (hh : h - (fun _ => 1) ∈ L) (hg : g - (fun _ => 1) ∈ M)
    (left right : Set J)
    (inL : ∀ i, h i ≠ 0 → positions i ∈ left)
    (inR : ∀ i, g i ≠ 0 → positions i ∈ right) :
    (left ∩ right).Nonempty := by
  obtain ⟨i, hi, gi⟩ := common _ hh _ hg
  change h i - 1 = 0 at hi
  change g i - 1 = 0 at gi
  exact ⟨positions i, inL i ((sub_eq_zero.mp hi).symm ▸ one_ne_zero),
                     inR i ((sub_eq_zero.mp gi).symm ▸ one_ne_zero)⟩

/-- Distinct true edges occupy disjoint address sets. -/
theorem sameEdge (cell left right : A → Set J)
    (distinct : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hl : ∀ i, left i ⊆ cell i) (hr : ∀ i, right i ⊆ cell i)
    (meet : ∀ i, (left i ∩ right i).Nonempty)
    (i j : A) : (left i ∩ right j).Nonempty ↔ i = j := by
  constructor
  · rintro ⟨x, hi, hj⟩
    by_contra bad
    exact Set.disjoint_left.mp (distinct i j bad) (hl i hi) (hr j hj)
  · rintro rfl
    exact meet i

/-- If the target is invisible in one alphabet, it is absent in both
    decompositions of that alphabet. Otherwise only its atom is common. -/
theorem commonTerms (first second target : Set J)
    (isolated : Disjoint first second) :
    (first ∪ target) ∩ (second ∪ target) = target := by
  ext x
  constructor
  · rintro ⟨h | h, g | g⟩
    · exact (Set.disjoint_left.mp isolated h g).elim
    · exact g
    · exact h
    · exact h
  · intro h
    exact ⟨Or.inr h, Or.inr h⟩

#print axioms overlap
#print axioms sameEdge
#print axioms commonTerms
end CommonSupportInScatteredOldMeasurements
