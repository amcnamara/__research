import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
namespace SmoothedSpectatorLoss

/-- Fourth moment of the two-point scalar which dominates every local
multiplicity pattern after absolute values. -/
theorem one (a b : ℝ) :
    (a + 2*b)^4 / 5 + 4*(a - b/2)^4 / 5 ≤ (a^2 + 5*b^2)^2 := by
  nlinarith only [sq_nonneg (2*a*b - 3*b^2/2), sq_nonneg (b^2)]

/-- Inductive tensorization step with arbitrary weights on previous letters.
The budgets A and B are bounds on fourth moments to power one half. -/
theorem tensor {ι : Type*} (s : Finset ι) (p x y : ι → ℝ) (A B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∑ i ∈ s, p i * (x i)^4 ≤ A^2)
    (hy : ∑ i ∈ s, p i * (y i)^4 ≤ B^2) :
    ∑ i ∈ s, p i * ((x i + 2*y i)^4 / 5 + 4*(x i - y i/2)^4 / 5)
      ≤ (A + 5*B)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (p i) * x i ^ 2) (fun i => Real.sqrt (p i) * y i ^ 2)
  have cross : ∑ i ∈ s, p i * x i^2 * y i^2 ≤ A * B := by
    apply le_of_sq_le_sq _ (mul_nonneg hA hB)
    have a (i : ι) : (Real.sqrt (p i) * x i ^ 2)^2 = p i * x i ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (hp i)]
      ring
    have b (i : ι) : (Real.sqrt (p i) * y i ^ 2)^2 = p i * y i ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (hp i)]
      ring
    have c (i : ι) : Real.sqrt (p i) * x i ^ 2 * (Real.sqrt (p i) * y i ^ 2)
        = p i * x i ^ 2 * y i ^ 2 := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp i), mul_assoc]
    simp_rw [a,b,c] at cs
    rw [mul_pow]
    apply cs.trans
    exact mul_le_mul hx hy (sum_nonneg fun i _ => mul_nonneg (hp i) (by positivity))
      (sq_nonneg A)
  calc
    _ ≤ ∑ i ∈ s, p i * (x i^2 + 5*y i^2)^2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one _ _) (hp i)
    _ = (∑ i ∈ s, p i * x i^4) + 10*(∑ i ∈ s, p i * x i^2 * y i^2) +
          25*(∑ i ∈ s, p i * y i^4) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith only [hx, hy, cross]

/-- Use the clipped site influences themselves as the one-copy witness
weights. Their sum is bounded by K, regardless of the number of sites. -/
theorem clipped {ι : Type*} (s : Finset ι) (I : ι → ℝ) {A B e K : ℝ}
    (hB : 0 ≤ B) (hK : ∑ i ∈ s, I i ≤ K)
    (h : ∑ i ∈ s, I i ^ 2 ≤ A*e*Real.sqrt (∑ i ∈ s, I i ^ 2) +
      B*e^2*(∑ i ∈ s, I i)) :
    ∑ i ∈ s, I i ^ 2 ≤ (A^2+2*B*K)*e^2 := by
  have hp : 0 ≤ ∑ i ∈ s, I i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc := sq_nonneg (A*e - Real.sqrt (∑ i ∈ s, I i ^ 2))
  rw [sub_sq, Real.sq_sqrt hp] at hc
  linarith only [hc, h, mul_le_mul_of_nonneg_left hK (mul_nonneg hB (sq_nonneg e))]

/-- Balance the loss on retained weights against the loss on the opposite
side's light columns, using the rank of just one retained head. -/
theorem threshold {e R : ℝ} (he : 0 < e) (hR : 0 < R) :
    e^2 / (e / Real.sqrt R) + R * (e / Real.sqrt R) = 2 * e * Real.sqrt R := by
  have hr := Real.sqrt_pos.mpr hR
  field_simp
  nlinarith only [congrArg (fun t : ℝ => e * t) (Real.sq_sqrt hR.le), Real.sq_sqrt hR.le]

/-- Exact optimum over spectral cutoffs, attained by taking precisely the
weights greater than the squared error. -/
theorem chooseHead {ι : Type*} (s : Finset ι) (w : ι → ℝ) (e : ℝ) (head : ι → Prop)
    [DecidablePred head] :
    (∑ i ∈ s, if e^2 < w i then e^2 else w i) = ∑ i ∈ s, min (w i) (e^2) ∧
    (∑ i ∈ s, min (w i) (e^2)) ≤ ∑ i ∈ s, if head i then e^2 else w i := by
  constructor
  · apply sum_congr rfl
    intro i _
    split
    · exact (min_eq_right (by linarith)).symm
    · exact (min_eq_left (by linarith)).symm
  · apply sum_le_sum
    intro i _
    split
    · exact min_le_right _ _
    · exact min_le_left _ _

#print axioms one
#print axioms tensor
#print axioms clipped
#print axioms threshold
#print axioms chooseHead
end SmoothedSpectatorLoss
