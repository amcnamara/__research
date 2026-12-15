import Mathlib.Tactic

namespace IndependentPacksOfLongParityColumns

-- Only the projections of the short columns onto good coordinates matter.
-- This bound has no factor for the number of columns.
theorem spread {I B : Type} [Fintype B] [DecidableEq B] {K : Type} [Field K]
    [DecidableEq K] (v : I → B → K) (short : Finset I) (h t : ℕ)
    (size : ∀ i ∈ short, (Finset.univ.filter fun b => v i b ≠ 0).card ≤ h)
    (rank : Module.finrank K (Submodule.span K (v '' (short : Set I))) ≤ t) :
    (short.biUnion (fun i => Finset.univ.filter fun b => v i b ≠ 0)).card ≤ h * t := by
  classical
  let supp (i : I) := Finset.univ.filter fun b => v i b ≠ 0
  let space (S : Finset I) := Submodule.span K (v '' (S : Set I))
  have aux (S : Finset I) (sub : S ⊆ short) :
      (S.biUnion supp).card ≤ h * Module.finrank K (space S) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S _ ih =>
      specialize ih (fun j hj => sub (Finset.mem_insert_of_mem hj))
      have mono : space S ≤ space (insert i S) :=
        Submodule.span_mono (Set.image_mono (by simp))
      by_cases dep : v i ∈ space S
      · have covered : supp i ⊆ S.biUnion supp := by
          intro b hb
          by_contra hmiss
          have zero : space S ≤ LinearMap.ker (LinearMap.proj b : (B → K) →ₗ[K] K) := by
            apply Submodule.span_le.mpr
            rintro _ ⟨j,hj,rfl⟩
            change v j b = 0
            by_contra hn
            exact hmiss (Finset.mem_biUnion.mpr ⟨j,hj,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b,hn⟩⟩)
          exact (Finset.mem_filter.mp hb).2 (zero dep)
        rw [Finset.biUnion_insert, Finset.union_eq_right.mpr covered]
        exact ih.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono mono))
      · have strict : space S < space (insert i S) := by
          refine lt_of_le_of_ne mono ?_
          intro equal
          apply dep
          rw [equal]
          exact Submodule.subset_span (Set.mem_image_of_mem v (by simp))
        have gain := Submodule.finrank_lt_finrank_of_lt strict
        rw [Finset.biUnion_insert]
        calc
          _ ≤ (supp i).card + (S.biUnion supp).card := Finset.card_union_le _ _
          _ ≤ h + h * Module.finrank K (space S) :=
            Nat.add_le_add (size i (sub (by simp))) ih
          _ = h * (Module.finrank K (space S) + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ gain
  exact (aux short (Finset.Subset.refl _)).trans (Nat.mul_le_mul_left _ rank)

#print axioms spread

end IndependentPacksOfLongParityColumns
