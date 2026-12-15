import TwoFilledColoursOnOnePureRow

namespace TernaryProbe

open MvPolynomial FormalAffinePC TwoFilledColours

variable {σ K : Type} [Field K]

theorem series {S : Set (MvPolynomial σ K)} {x y z : MvPolynomial σ K}
    (hx : Aff x) (hy : Aff y) (hz : Aff z)
    (left : Der S 3 (x*y)) (right : Der S 3 ((1-y)*z)) : Der S 3 (x*z) := by
  have u := left.byAffine (Nat.add_le_add_right (two hx hy) 1) hz
  have v := right.byAffine (Nat.add_le_add_right (two (comp hy) hz) 1) hx
  convert u.add v using 1
  ring

/-- Every pair of end factors, however far apart, stays at cap three. -/
theorem chain {S : Set (MvPolynomial σ K)} {x : MvPolynomial σ K}
    (y : ℕ → MvPolynomial σ K) (n : ℕ)
    (hx : Aff x) (hy : ∀ i ≤ n, Aff (y i)) (start : Der S 3 (x*y 0))
    (link : ∀ i < n, Der S 3 ((1-y i)*y (i+1))) : Der S 3 (x*y n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have a := ih (fun i h => hy i (Nat.le_succ_of_le h)) (fun i h =>
      link i (Nat.lt_succ_of_lt h))
    exact series hx (hy n (Nat.le_succ n)) (hy _ le_rfl) a (link n (Nat.lt_succ_self _))

theorem sumLines {S : Set (MvPolynomial σ K)} {d : ℕ} {ι : Type} (A : Finset ι)
    (f : ι → MvPolynomial σ K) (each : ∀ i ∈ A, Der S d (f i)) :
    Der S d (∑ i ∈ A, f i) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (each i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      each j (Finset.mem_insert_of_mem hj))

theorem timesLow {S : Set (MvPolynomial σ K)} {d : ℕ} {p q : MvPolynomial σ K}
    (hp : Der S d p) (room : p.totalDegree + q.totalDegree ≤ d) :
    Der S d (p*q) := by
  have single : ∀ (s : σ →₀ ℕ) (a : K), p.totalDegree +
      (monomial s a : MvPolynomial σ K).totalDegree ≤ d →
      Der S d (p * monomial s a) := by
    apply induction_on_monomial (motive := fun r =>
      p.totalDegree + r.totalDegree ≤ d → Der S d (p*r))
    · intro a _
      simpa only [smul_eq_C_mul, mul_comm] using hp.scale a
    · intro r i ih h
      by_cases hr : r = 0
      · rw [hr, zero_mul, mul_zero]
        exact .zero
      have hi := ih ((Nat.add_le_add_left
        (show r.totalDegree ≤ (r*X i).totalDegree by
          rw [EditedHallLine.degreeProduct r (X i) hr (X_ne_zero i), totalDegree_X]
          exact Nat.le_succ _) _).trans h)
      rw [← mul_assoc]
      exact .times i hi (by rw [mul_assoc]; exact (totalDegree_mul _ _).trans h)
  rw [q.as_sum, Finset.mul_sum]
  apply sumLines
  intro s hs
  exact single s _ ((Nat.add_le_add_left
    ((totalDegree_monomial_le _ _).trans (le_totalDegree hs)) _).trans room)

/-- One affine test failing at a point kills its interpolating polynomial.
    Its eigenvalue equation may itself have required the full cap. -/
theorem removePoint {S : Set (MvPolynomial σ K)} {p q : MvPolynomial σ K}
    {d : ℕ} {a : K} (ha : a ≠ 0) (pin : Der S d p)
    (room : p.totalDegree + q.totalDegree ≤ d)
    (eigen : Der S d (p*q-a • q)) : Der S d q := by
  have neg := eigen.scale (-1 : K)
  rw [neg_one_smul] at neg
  have sub := (timesLow pin room).add neg
  rw [← sub_eq_add_neg, sub_sub_cancel] at sub
  simpa only [inv_smul_smul₀ ha] using sub.scale a⁻¹

#print axioms TernaryProbe.chain
#print axioms TernaryProbe.removePoint

end TernaryProbe
