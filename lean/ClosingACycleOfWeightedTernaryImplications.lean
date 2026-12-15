import TwoFilledColoursOnOnePureRow

namespace TernaryCycleClosure
open MvPolynomial FormalAffinePC TwoFilledColours

variable {σ ι K : Type} [Field K] {T : Set (MvPolynomial σ K)}

theorem follow {x y z : MvPolynomial σ K}
    (hx : Aff (x-1)) (hy : Aff y) (hy' : Aff (y-1)) (hz : Aff z)
    (p : Der T 3 ((x-1)*y)) (q : Der T 3 ((y-1)*z)) :
    Der T 3 ((x-1)*z) := by
  have a := p.byAffine (Nat.add_le_add_right (two hx hy) 1) hz
  have b := q.byAffine (Nat.add_le_add_right (two hy' hz) 1) hx
  have r : Der T 3 (-((y-1)*z*(x-1))) := by
    simpa only [neg_one_smul] using b.scale (-1 : K)
  convert a.add r using 1
  ring

private theorem sumRows (I : Finset ι) (f : ι → MvPolynomial σ K)
    (h : ∀ i ∈ I, Der T 3 (f i)) : Der T 3 (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Der.zero : Der T 3 0)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i
      (Finset.mem_insert_of_mem hi)))

private theorem diff {p q : MvPolynomial σ K}
    (a : Der T 3 p) (b : Der T 3 q) : Der T 3 (p-q) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using a.add (b.scale (-1 : K))

private theorem cancel {p : MvPolynomial σ K} {s : K}
    (hs : s ≠ 0) (h : Der T 3 (s • p)) : Der T 3 p := by
  simpa only [smul_smul,inv_mul_cancel₀ hs,one_smul] using h.scale s⁻¹

/-- Only paths to and from a single reference index j are used. -/
theorem finish (I : Finset ι) (x : ι → MvPolynomial σ K)
    (w : ι → K) (s : K) (j : ι)
    (Z : MvPolynomial σ K) (eq : Z = ∑ i ∈ I, w i • x i)
    (a : Aff (Z - s • 1)) (b : Aff (x j - 1)) (c : Aff (x j))
    (total : Der T 3 (Z - s • 1))
    (outward : ∀ i ∈ I, Der T 3 ((x j - 1) * x i))
    (inward : ∀ i ∈ I, Der T 3 ((x i - 1) * x j))
    (h₀ : s ≠ 0) (h₁ : (∑ i ∈ I, w i) ≠ s) : Der T 3 1 := by
  have ZA : Der T 3 ((x j - 1) * Z) := by
    rw [eq,Finset.mul_sum]
    simp_rw [mul_smul_comm]
    exact sumRows _ _ fun i hi => (outward i hi).scale (w i)
  have ZB : Der T 3 ((Z - (∑ i ∈ I, w i) • 1) * x j) := by
    rw [eq,Finset.sum_smul,← Finset.sum_sub_distrib,Finset.sum_mul]
    simp_rw [← smul_sub,smul_mul_assoc]
    exact sumRows _ _ fun i hi => (inward i hi).scale (w i)
  have bound : (Z - s • 1).totalDegree + 1 ≤ 3 := by
    have := affineDegree a
    omega
  have A : Der T 3 (x j - 1) := by
    apply cancel h₀
    convert diff ZA (total.byAffine bound b) using 1
    rw [sub_mul Z (s • 1),smul_mul_assoc,one_mul]
    ring
  have B : Der T 3 (x j) := by
    apply cancel (sub_ne_zero.mpr h₁)
    convert diff (total.byAffine bound c) ZB using 1
    simp only [sub_mul,smul_mul_assoc,one_mul,sub_smul]
    ring
  simpa using diff B A

#print axioms follow
#print axioms finish
end TernaryCycleClosure
