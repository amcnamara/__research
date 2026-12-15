import DegreeOfAnEditedHallLine

namespace FormalAffinePC

open MvPolynomial

variable {σ τ K : Type} [Field K]

/-- Bounded-degree polynomial calculus in the formal polynomial ring.
The caller includes Boolean and (for PCR) complement equations in S.
Zero is harmless: a zero parent may be omitted or scaled from an axiom. -/
inductive Der (S : Set (MvPolynomial σ K)) (d : ℕ) : MvPolynomial σ K → Prop where
  | zero : Der S d 0
  | axiomLine {p} : p ∈ S → p.totalDegree ≤ d → Der S d p
  | add {p q} : Der S d p → Der S d q → Der S d (p+q)
  | scale (a : K) {p} : Der S d p → Der S d (a • p)
  | times (i : σ) {p} : Der S d p → (p * X i).totalDegree ≤ d → Der S d (p * X i)

theorem Der.raise {S : Set (MvPolynomial σ K)} {p : MvPolynomial σ K}
    {d e : ℕ} (hp : Der S d p) (le : d ≤ e) : Der S e p := by
  induction hp with
  | zero => exact .zero
  | axiomLine h b => exact .axiomLine h (b.trans le)
  | add _ _ r s => exact .add r s
  | scale a _ r => exact .scale a r
  | times i _ h r => exact .times i r (h.trans le)

theorem Der.degree {S : Set (MvPolynomial σ K)} {p : MvPolynomial σ K}
    {d : ℕ} (hp : Der S d p) : p.totalDegree ≤ d := by
  induction hp with
  | zero => simp
  | axiomLine _ b => exact b
  | add _ _ r s => exact (totalDegree_add _ _).trans (max_le r s)
  | scale a _ r => exact (totalDegree_smul_le a _).trans r
  | times _ _ h _ => exact h

theorem affineDegree {q : MvPolynomial τ K}
    (aff : q ∈ Submodule.span K (insert 1 (Set.range X))) :
    q.totalDegree ≤ 1 := by
  induction aff using Submodule.span_induction with
  | mem v hv =>
    rcases hv with rfl | ⟨i, rfl⟩ <;> simp
  | zero => simp
  | add _ _ _ _ r s => exact (totalDegree_add _ _).trans (max_le r s)
  | smul a _ _ r => exact (totalDegree_smul_le a _).trans r

/-- Bound the substituted degree of the actual line, independently of
the degrees in its history. A cancellation may have lowered its degree. -/
theorem imageDegree (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (affine : ∀ i, φ (X i) ∈ Submodule.span K (insert 1 (Set.range X)))
    (p : MvPolynomial σ K) : (φ p).totalDegree ≤ p.totalDegree := by
  have mon : ∀ (s : σ →₀ ℕ) (a : K), (φ (monomial s a)).totalDegree ≤
      (monomial s a : MvPolynomial σ K).totalDegree := by
    apply induction_on_monomial (motive := fun q => (φ q).totalDegree ≤ q.totalDegree)
    · intro a
      have hc := φ.commutes a
      rw [algebraMap_eq, algebraMap_eq] at hc
      rw [hc, totalDegree_C, totalDegree_C]
    · intro q i ih
      by_cases h : q = 0
      · simp [h]
      rw [map_mul, EditedHallLine.degreeProduct q (X i) h (X_ne_zero i), totalDegree_X]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (affineDegree (affine i)))
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  exact (mon s _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))

theorem Der.byAffine {S : Set (MvPolynomial τ K)} {d : ℕ}
    {p q : MvPolynomial τ K} (hp : Der S d p) (space : p.totalDegree + 1 ≤ d)
    (aff : q ∈ Submodule.span K (insert 1 (Set.range X))) : Der S d (p*q) := by
  induction aff using Submodule.span_induction with
  | mem v hv =>
    rcases hv with rfl | ⟨i, rfl⟩
    · simpa using hp
    · exact .times i hp ((totalDegree_mul _ _).trans (by simpa using space))
  | zero => rw [mul_zero]; exact .zero
  | add _ _ _ _ r s => rw [mul_add]; exact .add r s
  | smul a _ _ r => rw [mul_smul_comm]; exact .scale a r

/-- Arbitrary mixed Boolean and formal complement axioms are allowed,
at the cost of actually deriving each substituted axiom. -/
theorem translate
    (S : Set (MvPolynomial σ K)) (T : Set (MvPolynomial τ K)) (d h : ℕ)
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (affine : ∀ i, φ (X i) ∈ Submodule.span K (insert 1 (Set.range X)))
    (axioms : ∀ p ∈ S, Der T h (φ p))
    {p : MvPolynomial σ K} (hp : Der S d p) :
    Der T (max d h) (φ p) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | axiomLine a _ => exact (axioms _ a).raise (le_max_right _ _)
  | add _ _ r s => rw [map_add]; exact .add r s
  | scale a _ r => rw [map_smul]; exact .scale a r
  | @times i q _ b r =>
    by_cases z : q = 0
    · rw [z, zero_mul, map_zero]; exact .zero
    rw [EditedHallLine.degreeProduct q (X i) z (X_ne_zero i), totalDegree_X] at b
    rw [map_mul]
    exact r.byAffine ((Nat.add_le_add_right (imageDegree φ affine q) 1).trans
      (b.trans (le_max_left _ _))) (affine i)

theorem refutation (S : Set (MvPolynomial σ K)) (T : Set (MvPolynomial τ K))
    (d h : ℕ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (affine : ∀ i, φ (X i) ∈ Submodule.span K (insert 1 (Set.range X)))
    (axioms : ∀ p ∈ S, Der T h (φ p)) (hp : Der S d 1) :
    Der T (max d h) 1 := by
  simpa only [map_one] using translate S T d h φ affine axioms hp

#print axioms Der.degree
#print axioms imageDegree
#print axioms translate
#print axioms refutation

end FormalAffinePC
