import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Overlaps of many violation lists in a public affine chart.
Each Pᵢ is an orthogonal projection. Their sum is inverted on its range.
No compatibility of the output readings is needed except their local
errors against a common linear map on the individual input subspaces.
-/
namespace OverlappingViolationSubspaces
open scoped RealInnerProductSpace
open Finset
variable {I J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [Module ℝ F]

/-- The list length enters only once in the *squared* output error. -/
theorem combine (S : Finset I) (P : I → E →ₗ[ℝ] E) (A : I → E →ₗ[ℝ] F)
    (O : E →ₗ[ℝ] F) (x v : E) (eps c : ℝ)
    (orth : ∀ i ∈ S, ∀ y, ⟪P i y, y⟫ = ‖P i y‖ ^ 2)
    (preimage : ∑ i ∈ S, P i v = x) (bound : ‖v‖ ≤ c * ‖x‖)
    (accurate : ∀ i ∈ S, ∀ y, ‖A i y - O (P i y)‖ ≤ eps * ‖P i y‖) :
    ‖(∑ i ∈ S, A i v) - O x‖ ^ 2 ≤ S.card * eps^2 * c * ‖x‖^2 := by
  have part : ∑ i ∈ S, ‖P i v‖^2 ≤ c * ‖x‖^2 := by
    calc
      _ = ∑ i ∈ S, ⟪P i v, v⟫ := sum_congr rfl (fun i h => (orth i h v).symm)
      _ = ⟪x, v⟫ := by rw [← sum_inner, preimage]
      _ ≤ ‖x‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm x v)
      _ ≤ ‖x‖ * (c * ‖x‖) := mul_le_mul_of_nonneg_left bound (norm_nonneg _)
      _ = _ := by ring
  let e := fun i => A i v - O (P i v)
  have total : (∑ i ∈ S, A i v) - O x = ∑ i ∈ S, e i := by
    unfold e
    rw [sum_sub_distrib, ← map_sum, preimage]
  have localSq : ∑ i ∈ S, ‖e i‖^2 ≤ eps^2 * (c * ‖x‖^2) := by
    calc
      _ ≤ ∑ i ∈ S, (eps * ‖P i v‖)^2 :=
        sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (accurate i hi v) 2
      _ = eps^2 * ∑ i ∈ S, ‖P i v‖^2 := by simp only [mul_pow, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left part (sq_nonneg _)
  rw [total]
  calc
    _ ≤ (∑ i ∈ S, ‖e i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ S.card * ∑ i ∈ S, ‖e i‖^2 := by
      simpa only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖e i‖)
    _ ≤ S.card * (eps^2 * (c * ‖x‖^2)) :=
      mul_le_mul_of_nonneg_left localSq (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Bounding the discarded part of a rectangular overlap by the same
absolute kernel sum on each row and column. -/
theorem discarded (S : Finset I) (T : Finset J) (r : I → J → ℝ) (w : I → J → ℝ)
    (x : J → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (weights : ∀ i ∈ S, ∀ j ∈ T, |r i j| ≤ w i j)
    (row : ∀ i ∈ S, ∑ j ∈ T, w i j ≤ a)
    (col : ∀ j ∈ T, ∑ i ∈ S, w i j ≤ a) :
    ∑ i ∈ S, (∑ j ∈ T, r i j * x j)^2 ≤ a^2 * ∑ j ∈ T, (x j)^2 := by
  have single (i : I) (hi : i ∈ S) :
      (∑ j ∈ T, r i j * x j)^2 ≤ a * ∑ j ∈ T, w i j * (x j)^2 := by
    have pos (j : J) (hj : j ∈ T) := (abs_nonneg _).trans (weights i hi j hj)
    have comp : |∑ j ∈ T, r i j * x j| ≤ ∑ j ∈ T, w i j * |x j| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (weights i hi j hj) (abs_nonneg _)
    have cs := sum_mul_sq_le_sq_mul_sq T (fun j => Real.sqrt (w i j))
      (fun j => Real.sqrt (w i j) * |x j|)
    have rewrite (j : J) (hj : j ∈ T) : Real.sqrt (w i j)^2 = w i j :=
      Real.sq_sqrt (pos j hj)
    simp only [← mul_assoc, ← sq, mul_pow, sq_abs] at cs
    have reduce (f : J → ℝ) :
        (∑ j ∈ T, Real.sqrt (w i j)^2 * f j) = ∑ j ∈ T, w i j * f j :=
      sum_congr rfl fun j hj => by rw [rewrite j hj]
    rw [sum_congr rfl rewrite, reduce, reduce] at cs
    have bound := pow_le_pow_left₀ (abs_nonneg _) comp 2
    rw [sq_abs] at bound
    exact bound.trans (cs.trans (mul_le_mul_of_nonneg_right (row i hi)
      (sum_nonneg fun j hj => mul_nonneg (pos j hj) (sq_nonneg _))))
  refine (sum_le_sum single).trans ?_
  rw [← mul_sum, sum_comm, sq a, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  exact sum_le_sum fun j hj => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (col j hj) (sq_nonneg _)

end OverlappingViolationSubspaces
#print axioms OverlappingViolationSubspaces.combine
#print axioms OverlappingViolationSubspaces.discarded
