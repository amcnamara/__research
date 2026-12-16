import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Extract independent outside rows. Any site covered by a row
    is covered by one of the extracted rows. -/

namespace SignedFilters
open Module
variable {I J k : Type} [Field k] [Fintype I] [Fintype J]

/-- R has the relevant row coefficients for its domain and the
    columns outside the prefix for its target. The hypotheses on
    the support of v bound the number of independent combinations
    that can have support entirely inside the prefix. -/
theorem visible (R : (I → k) →ₗ[k] (J → k)) (v : I → J → k)
    (member : ∀ i, v i ∈ LinearMap.range R)
    (width : ∀ i, ∃ s : Finset J, s.card ≤ 3 ∧ ∀ j, v i j ≠ 0 → j ∈ s)
    (B : Finset J) (cover : ∀ j ∈ B, ∃ i, v i j ≠ 0)
    (m : ℕ) (boundary : 4 * Fintype.card I ≤ 5 * m)
    (growth : 19 * Fintype.card I ≤ 10 * (m+B.card)) :
    24 * finrank k (LinearMap.ker R) ≤ 19 * m := by
  classical
  obtain ⟨T,subset,size,eq,_⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn k (Set.range v)
  have bound : Submodule.span k (Set.range v) ≤ LinearMap.range R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact member i
  have num := Submodule.finrank_mono bound
  let supp (x : J → k) := Finset.univ.filter fun j => x j ≠ 0
  have three : ∀ x ∈ T, (supp x).card ≤ 3 := by
    intro x hx
    obtain ⟨i,rfl⟩ := subset hx
    obtain ⟨s,hs,hj⟩ := width i
    exact le_trans (Finset.card_le_card fun j h => hj j (Finset.mem_filter.mp h).2) hs
  have all : B ⊆ T.biUnion supp := by
    intro j hj
    obtain ⟨i,hi⟩ := cover j hj
    by_contra hmiss
    have sub : Submodule.span k (Set.range v) ≤
        LinearMap.ker (LinearMap.proj j : (J → k) →ₗ[k] k) := by
      rw [← eq]
      apply Submodule.span_le.mpr
      intro y hy
      apply LinearMap.mem_ker.mpr
      change y j = 0
      by_contra nz
      exact hmiss (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩)
    exact hi (LinearMap.mem_ker.mp (sub (Submodule.subset_span (Set.mem_range_self i))))
  have lim := le_trans (Finset.card_le_card all)
    (Finset.card_biUnion_le_card_mul T supp 3 three)
  have r := R.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at r
  omega

end SignedFilters

#print axioms SignedFilters.visible
