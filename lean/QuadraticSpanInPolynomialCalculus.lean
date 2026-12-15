import QuadraticProofInvariantAfterAnchoringATernaryLink

namespace FormalAffinePC
open MvPolynomial

variable {σ τ ι K : Type} [Field K]

/-- A row certificate for a quadratic lower bound. Columns of F are the
retained axiom images. Each component of R reads one coefficient from
quadratic terms only and may use its own small window. -/
theorem noRefutationByQuadraticRecovery
    (S : Set (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (affine : ∀ i, φ (X i) ∈ Submodule.span K (insert 1 (Set.range X)))
    (F : (ι → K) →ₗ[K] MvPolynomial τ K)
    (R : MvPolynomial τ K →ₗ[K] (ι → K))
    (V : Submodule K (MvPolynomial τ K))
    (rep : ∀ p ∈ V, ∃ v, F v = p)
    (rows : ∀ p ∈ S, φ p ∈ V ∧ (φ p).totalDegree ≤ 2)
    (recover : ∀ v, R (F v) = v)
    (low : ∀ p, p.totalDegree < 2 → R p = 0) :
    ¬ Der S 2 1 := by
  have vanish : ∀ p ∈ V, p.totalDegree < 2 → p = 0 := by
    intro p hp h
    obtain ⟨v,rfl⟩ := rep p hp
    have e : v = 0 := (recover v).symm.trans (low _ h)
    rw [e, map_zero]
  have no : ¬ Der (V : Set (MvPolynomial τ K)) 2 1 := by
    apply AnchoredProofInvariant.survives _ ∅ V 2 (fun _ h _ => h)
    · intro p hp bound
      rw [vanish p hp bound]
      exact Submodule.zero_mem _
    · intro p hp
      exact False.elim hp
    · intro h
      exact one_ne_zero (vanish 1 h (by simp))
  intro proof
  apply no
  have lift : ∀ p ∈ S, Der (V : Set _) 2 (φ p) :=
    fun p hp => .axiomLine (rows p hp).1 (rows p hp).2
  exact refutation S (V : Set _) 2 2 φ affine lift proof

#print axioms noRefutationByQuadraticRecovery
end FormalAffinePC
