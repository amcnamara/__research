import AffineSubstitutionInPolynomialCalculus

namespace AnchoredProofInvariant
open FormalAffinePC MvPolynomial

variable {σ K : Type} [Field K]

/-- It suffices to check allowed products on a spanning set of low rows.
The premise on the span is about every cancellation in W. -/
theorem line_mem
    (S L : Set (MvPolynomial σ K)) (W : Submodule K (MvPolynomial σ K)) (d : ℕ)
    (old : ∀ p ∈ S, p.totalDegree ≤ d → p ∈ W)
    (low : ∀ p ∈ W, p.totalDegree < d → p ∈ Submodule.span K L)
    (ready : ∀ p ∈ L, ∀ i, p * X i ∈ W)
    {p : MvPolynomial σ K} (hp : Der S d p) :
    p ∈ W := by
  have stable : ∀ q ∈ Submodule.span K L, ∀ i, q * X i ∈ W := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q h => exact ready q h
    | zero => intro i; simp
    | add _ _ _ _ v w =>
      intro i
      rw [add_mul]
      exact W.add_mem (v i) (w i)
    | smul a _ _ v =>
      intro i
      rw [smul_mul_assoc]
      exact W.smul_mem a (v i)
  induction hp with
  | zero => exact W.zero_mem
  | axiomLine h t => exact old _ h t
  | add _ _ v w => exact W.add_mem v w
  | scale a _ v => exact W.smul_mem a v
  | @times i q _ b v =>
    by_cases z : q = 0
    · simp [z]
    rw [EditedHallLine.degreeProduct q (X i) z (X_ne_zero i), totalDegree_X] at b
    exact stable q (low q v b) i

theorem survives
    (S L : Set (MvPolynomial σ K)) (W : Submodule K (MvPolynomial σ K)) (d : ℕ)
    (old : ∀ p ∈ S, p.totalDegree ≤ d → p ∈ W)
    (low : ∀ p ∈ W, p.totalDegree < d → p ∈ Submodule.span K L)
    (ready : ∀ p ∈ L, ∀ i, p * X i ∈ W)
    (proper : (1 : MvPolynomial σ K) ∉ W) :
    ¬ Der S d 1 :=
  fun h => proper (line_mem S L W d old low ready h)

#print axioms line_mem
#print axioms survives

end AnchoredProofInvariant
