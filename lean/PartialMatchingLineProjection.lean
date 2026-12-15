import AffineSubstitutionInPolynomialCalculus

/- Restrict, expand formal complements, and discard monomials that are not
partial matchings. The resulting linear map need not preserve multiplication.
The source trace checks the projected degree only at the point of reuse. -/
namespace PartialMatchingLineProjection
open MvPolynomial FormalAffinePC

variable {σ τ K : Type} [Field K]
abbrev Poly (ι F : Type) [Field F] := MvPolynomial ι F

inductive Trace (S : Set (Poly σ K)) (L : Poly σ K →ₗ[K] Poly τ K)
    (d : ℕ) : Poly σ K → Prop where
  | zero : Trace S L d 0
  | input {p} : p ∈ S → Trace S L d p
  | add {p q} : Trace S L d p → Trace S L d q → Trace S L d (p+q)
  | scale (a : K) {p} : Trace S L d p → Trace S L d (a • p)
  | use (i : σ) {p} : Trace S L d p → (L p).totalDegree ≤ d →
      Trace S L d (p * X i)

variable {S : Set (Poly σ K)} {T : Set (Poly τ K)}
  {L : Poly σ K →ₗ[K] Poly τ K} {d : ℕ}

noncomputable def attach (p : Poly τ K) : List τ → Poly τ K
  | [] => p
  | j :: rest => attach (p * X j) rest

/-- A repeated edge or a conflict uses the indicated quadratic input,
with the rest of the matching attached by one variable at a time. -/
theorem multiple (a : K) (p : Poly τ K) (l : List τ)
    (h : p ∈ T) (space : p.totalDegree + l.length ≤ d+1) :
    Der T (d+1) (a • attach p l) := by
  apply Der.scale
  suffices ∀ (v : Poly τ K) (s : List τ), Der T (d+1) v →
      v.totalDegree + s.length ≤ d+1 → Der T (d+1) (attach v s) from
    this p l (.axiomLine h (by omega)) space
  intro v s
  induction s generalizing v with
  | nil => intro hv _; exact hv
  | cons i s ih =>
    intro hv hs
    have b : (v * X i).totalDegree ≤ v.totalDegree + 1 :=
      (totalDegree_mul _ _).trans (by simp)
    simp only [List.length_cons] at hs
    exact ih _ (.times i hv (by omega)) (by omega)

/-- Add independent corrections, whose number need not be small. -/
theorem sumCorrections {ι : Type} (s : Finset ι) (c : ι → Poly τ K)
    (h : ∀ j ∈ s, Der T (d+1) (c j)) :
    Der T (d+1) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The correction is a local Boolean or pair collision multiple (or zero)
for each surviving matching. Its derivation, not its truth, is required. -/
theorem transfer (image : σ → Poly τ K)
    (affine : ∀ i, image i ∈ Submodule.span K (insert 1 (Set.range X)))
    (axioms : ∀ p ∈ S, Der T (d+1) (L p))
    (repair : ∀ i p, (L p).totalDegree ≤ d →
      Der T (d+1) (L (p * X i) - L p * image i))
    {f} (h : Trace S L d f) : Der T (d+1) (L f) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | input ha => exact axioms _ ha
  | add _ _ hp hq => rw [map_add]; exact .add hp hq
  | scale a _ hp => rw [map_smul]; exact .scale a hp
  | @use i p _ b hp =>
    have t := hp.byAffine (Nat.add_le_add_right b 1) (affine i)
    simpa only [sub_add_cancel] using (Der.add (repair i p b) t)

#print axioms multiple
#print axioms sumCorrections
#print axioms transfer
end PartialMatchingLineProjection
