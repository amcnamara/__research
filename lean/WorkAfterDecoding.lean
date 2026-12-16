import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar inequalities used for a coherent prefix of the public decoder.
    The indices include records, buckets and possible changes. -/
namespace WorkAfterDecoding
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- One stratum of input columns.  The dual vector of the actual joint
    output gives b, bounded by the row norm v for the selected outputs.
    The other two arrays are the input column and the central map norms. -/
theorem dual (b u v m : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, b i ≤ v i)
    (cap : (∑ i, (b i)^2) ≤ 1) (unit : (∑ i, (u i)^2) ≤ 1) :
    (∑ i, b i * u i * m i)^2 ≤ ∑ i, v i * u i * (m i)^2 := by
  have norm : (∑ i, b i * u i) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ b u).trans
      ((mul_le_mul cap unit (by positivity) zero_le_one).trans (by simp))
  have nn (i : I) := mul_nonneg (hb i) (hu i)
  have cs := sum_mul_sq_le_sq_mul_sq univ
    (fun i => √(b i * u i)) (fun i => √(b i * u i) * m i)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (nn _)] at cs
  refine cs.trans ?_
  have pos : 0 ≤ ∑ i, b i * u i * (m i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (nn _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right norm pos).trans ?_
  rw [one_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hv i) (hu i)) (sq_nonneg _)

/-- Moving the right-side averaging outside the prefix. The kernel below
    is the overlap of the allowed change sets of two input words. -/
theorem overlap (a : I → ℝ) (f : I → J → ℝ) :
    (∑ j, (∑ i, a i * f i j)^2) =
    ∑ i, ∑ k, a i * a k * ∑ j, f i j * f k j := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The posterior is a subdistribution. A row with points removed is
    deliberately not renormalized. -/
theorem sparse (a : I → ℝ) (f : I → J → ℝ) (bound : ℝ)
    (ha : ∀ i, 0 ≤ a i) (cap : ∑ i, a i ≤ 1)
    (hb : 0 ≤ bound)
    (pay : ∀ i, a i ≠ 0 → (∑ k, a k * ∑ j, f i j * f k j) ≤ bound) :
    (∑ j, (∑ i, a i * f i j)^2) ≤ bound := by
  rw [overlap]
  calc
    _ ≤ ∑ i, a i * bound := by
      apply sum_le_sum
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      simpa only [mul_sum, mul_assoc] using
        mul_le_mul_of_nonneg_left (pay i hi) (ha i)
    _ ≤ bound := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right cap hb

/-- p is coherent mass per old bucket, X its load, and d the sum of
    probabilities of the individual columns. Both are unnormalized. -/
theorem dephase (p X d : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (nd : ∀ i, 0 ≤ d i) (cap : ∀ i, p i ≤ X i)
    (cols : ∀ i, p i ≤ X i * d i) :
    (∑ i, p i)^2 ≤ (∑ i, (X i)^2) * ∑ i, d i := by
  have point (i : I) : p i ≤ X i * √(d i) := by
    have pos := (nn i).trans (cap i)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (nd i), sq, sq, mul_assoc]
    exact mul_le_mul (cap i) (cols i) (nn i) pos
  have cs := sum_mul_sq_le_sq_mul_sq univ X (fun i => √(d i))
  simp only [Real.sq_sqrt (nd _)] at cs
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ => nn i)
    (sum_le_sum fun i _ => point i) 2).trans cs

#print axioms dual
#print axioms overlap
#print axioms sparse
#print axioms dephase
end WorkAfterDecoding
