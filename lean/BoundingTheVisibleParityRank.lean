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


/-- Every remaining set has a nonzero row with at most two hits there.
    The support may be large on the part already covered. -/
def Two (W : Submodule k (J → k)) (B : Finset J) : Prop :=
  ∀ T ⊆ B, T.Nonempty → ∃ w ∈ W, ∃ s : Finset J, s ⊆ T ∧ s.card ≤ 2 ∧ s.Nonempty ∧
    ∀ j, j ∈ s ↔ j ∈ T ∧ w j ≠ 0

theorem twoRank {B : Finset J} {W : Submodule k (J → k)}
    (h : Two W B) :
    B.card ≤ 2 * finrank k W := by
  classical
  induction B using Finset.strongInductionOn generalizing W
  rename_i B ih
  by_cases e : B.Nonempty
  · obtain ⟨w,hw,U,sub,sz,hit,flags⟩ := h B (by exact fun _ hx => hx) e
    obtain ⟨i,hi⟩ := hit
    have use := ((flags i).mp hi).2
    let W' := W ⊓ LinearMap.ker (LinearMap.proj i : (J → k) →ₗ[k] k)
    have lt : W' < W := by
      refine lt_iff_le_not_le.mpr ⟨inf_le_left,fun ge => use ?_⟩
      exact LinearMap.mem_ker.mp (ge hw).2
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    have tend : Two W' (B \ U) := by
      intro T st ne
      obtain ⟨v,hv,P,pT,pS,used,c⟩ := h T (st.trans Finset.sdiff_subset) ne
      let y := v - (v i / w i) • w
      have ok : y ∈ W' := by
        refine ⟨W.sub_mem hv (W.smul_mem _ hw),LinearMap.mem_ker.mpr ?_⟩
        change v i - (v i / w i) * w i = 0
        rw [div_mul_cancel₀ _ use,sub_self]
      refine ⟨y,ok,P,pT,pS,used,?_⟩
      intro j
      by_cases jt : j ∈ T
      · have wz : w j = 0 := by
          apply Classical.byContradiction
          intro nz
          have out := Finset.mem_sdiff.mp (st jt)
          exact out.2 ((flags j).mpr ⟨out.1,nz⟩)
        simpa [y,wz] using c j
      · simpa [jt] using c j
    have small := ih (B \ U) (Finset.sdiff_ssubset sub ⟨i,hi⟩) tend
    have sizes := Finset.card_sdiff_add_card_eq_card sub
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp e]

/-- Outside rank lower bound using neighbourhood expansion 19/10.
    Here m is the number of sites in the inspected part of the word. -/
theorem visibleTwo (R : (I → k) →ₗ[k] (J → k))
    (B : Finset J) (h : Two (LinearMap.range R) B)
    (m : ℕ) (boundary : 4 * Fintype.card I ≤ 5 * m)
    (growth : 19 * Fintype.card I ≤ 10 * (m+B.card)) :
    16 * finrank k (LinearMap.ker R) ≤ 9 * m := by
  have r := R.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at r
  have n := twoRank h
  omega

end SignedFilters

#print axioms SignedFilters.visible
#print axioms SignedFilters.visibleTwo
