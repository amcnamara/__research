import Mathlib.Tactic

namespace CleanParityComponent

/-- Keep the part of a spanning expression on which restriction changes
    neither the polynomial nor its evaluation. -/
theorem retain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Set V) (P : V →ₗ[K] V) (D : Submodule K V)
    (old edited : V →ₗ[K] K)
    (h : ∀ v ∈ T, (P v = v ∧ edited v = old v) ∨ (P v ∈ D ∧ edited v = 0))
    (f : V) (hf : f ∈ Submodule.span K T) :
    ∃ g ∈ Submodule.span K T, P f - g ∈ D ∧ edited f = old g := by
  induction hf using Submodule.span_induction with
  | mem v hv =>
    rcases h v hv with ⟨e, ev⟩ | ⟨d, ev⟩
    · exact ⟨v, Submodule.subset_span hv, by simp [e], ev⟩
    · exact ⟨0, Submodule.zero_mem _, by simpa using d, by simpa using ev⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp, by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨a, ha, pa, ea⟩ := ih
    obtain ⟨b, hb, pb, eb⟩ := jh
    refine ⟨a+b, Submodule.add_mem _ ha hb, ?_, by simp [ea, eb]⟩
    rw [map_add, add_sub_add_comm]
    exact D.add_mem pa pb
  | smul a f _ ih =>
    obtain ⟨g, hg, pg, eg⟩ := ih
    refine ⟨a • g, Submodule.smul_mem _ a hg, ?_, by simp [eg]⟩
    rw [map_smul, ← smul_sub]
    exact D.smul_mem _ pg

/-- Here L denotes the affine forms. In the application, D is spanned by
    constants and within-component differences of deleted positions.
    To use only the first conclusion take both evaluations zero. -/
theorem pay_and_repair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Set V) (P : V →ₗ[K] V) (D L : Submodule K V) (sub : D ≤ L)
    (old edited : V →ₗ[K] K)
    (zero : ∀ a ∈ Submodule.span K T, a ∈ L → old a = 0)
    (h : ∀ v ∈ T, (P v = v ∧ edited v = old v) ∨ (P v ∈ D ∧ edited v = 0))
    (f : V) (hf : f ∈ Submodule.span K T) (aff : P f ∈ L) :
    P f ∈ (Submodule.span K T ⊓ L) ⊔ D ∧ edited f = 0 := by
  obtain ⟨g, hg, difference, eqn⟩ := retain T P D old edited h f hf
  have gl : g ∈ L := by
    have m := L.sub_mem aff (sub difference)
    simpa using m
  refine ⟨?_, eqn.trans (zero g hg gl)⟩
  exact Submodule.mem_sup.mpr ⟨g, ⟨hg, gl⟩, P f - g, difference, by abel⟩

#print axioms retain
#print axioms pay_and_repair

end CleanParityComponent
