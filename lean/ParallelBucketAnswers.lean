import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The existential protocol needs one SAT question per candidate rank and
canonical bit. The bit is a property of the resulting *space*. The
chosen witnesses and their row order have no such uniqueness guarantee.
-/
namespace ParallelBucketAnswers
open Module Submodule

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem census [FiniteDimensional K V] (W : Set V) (r : ℕ)
    (trueRank : finrank K (span K W) = r) (P : Submodule K V → Prop) :
    P (span K W) ↔
    ∃ T : Finset V, ↑T ⊆ W ∧ T.card = r ∧ finrank K (span K (T : Set V)) = r ∧
      P (span K (T : Set V)) := by
  constructor
  · intro h
    obtain ⟨T, sub, size, same, _⟩ := exists_finset_span_eq_linearIndepOn K W
    exact ⟨T, sub, size.trans trueRank, by rw [same, trueRank], same.symm ▸ h⟩
  · rintro ⟨T, sub, _, rankT, h⟩
    rw [Submodule.eq_of_le_of_finrank_eq (span_mono sub) (rankT.trans trueRank.symm)] at h
    exact h

theorem arm (W : Set X) (Φ : X → V) (B : Set V)
    (same : span K B = span K (Φ '' W))
    (test : V →ₗ[K] K) (keeps answer : X → Prop)
    (indicator : ∀ x, test (Φ x) ≠ 0 ↔ keeps x ∧ answer x) :
    (∃ v ∈ B, test v ≠ 0) ↔ ∃ x ∈ W, keeps x ∧ answer x := by
  classical
  constructor
  · rintro ⟨v, hv, good⟩
    by_contra bad
    have hk : span K B ≤ LinearMap.ker test := by
      rw [same, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (by
        by_contra err
        exact bad ⟨x, hx, (indicator x).mp err⟩)
    exact good (LinearMap.mem_ker.mp (hk (subset_span hv)))
  · rintro ⟨x, hx, hit⟩
    by_contra bad
    have hk : span K (Φ '' W) ≤ LinearMap.ker test := by
      rw [← same, Submodule.span_le]
      intro v hv
      exact LinearMap.mem_ker.mpr (by
        by_contra err
        exact bad ⟨v, hv, err⟩)
    exact (indicator x).mpr hit (LinearMap.mem_ker.mp (hk (subset_span ⟨x,hx,rfl⟩)))

#print axioms census
#print axioms arm
end ParallelBucketAnswers
