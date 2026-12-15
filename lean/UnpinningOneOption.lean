import AffineSubstitutionInPolynomialCalculus

namespace FormalAffinePC

open MvPolynomial

variable {σ K : Type} [Field K] {S T : Set (MvPolynomial σ K)}
  {d : ℕ} {y : MvPolynomial σ K}

/-- Remove one trial equation by weighting every line with the tested option.
The imported axioms may themselves cost the larger degree. -/
theorem weightPinnedLine
    (aff : y ∈ Submodule.span K (insert 1 (Set.range X)))
    (boolean : Der S (d+1) ((y-1)*y))
    (lift : ∀ p ∈ T, p.totalDegree ≤ d → Der S (d+1) p)
    {q : MvPolynomial σ K} (h : Der (insert (y-1) T) d q) :
    Der S (d+1) (q*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | axiomLine mem b =>
    rcases Set.mem_insert_iff.mp mem with rfl | mem
    · exact boolean
    · exact (lift _ mem b).byAffine (Nat.add_le_add_right b 1) aff
  | add _ _ ih jh =>
    rw [add_mul]
    exact .add ih jh
  | scale a _ ih =>
    rw [smul_mul_assoc]
    exact .scale a ih
  | times i _ bound ih =>
    rw [mul_right_comm]
    apply Der.times i ih
    rw [mul_right_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add bound (affineDegree aff))

/-- The other branch can be satisfiable. No second refutation is used. -/
theorem excludeOption
    (aff : y ∈ Submodule.span K (insert 1 (Set.range X)))
    (boolean : Der S (d+1) ((y-1)*y))
    (lift : ∀ p ∈ T, p.totalDegree ≤ d → Der S (d+1) p)
    (refute : Der (insert (y-1) T) d 1) : Der S (d+1) y := by
  simpa only [one_mul] using weightPinnedLine aff boolean lift refute

#print axioms excludeOption
end FormalAffinePC
