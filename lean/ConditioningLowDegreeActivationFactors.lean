import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- A leaf can have arbitrarily small probability under the factor or
   zero mass under the signed functional.  No division by either mass
   in this part of the proof. -/
namespace ConditioningLowDegreeActivationFactors

open Finset

variable {T A I : Type}

theorem leaf (cuts : Finset T) (m : ℝ) (q v : T → ℝ)
    (mass : 0 ≤ m) (moments : ∀ t ∈ cuts, |v t| ≤ m)
    (stop : ∑ t ∈ cuts, |q t| ≤ 1) :
    0 ≤ m + ∑ t ∈ cuts, q t * v t := by
  have h : ∑ t ∈ cuts, -(|q t| * m) ≤ ∑ t ∈ cuts, q t * v t := by
    apply sum_le_sum
    intro t ht
    have b : |q t * v t| ≤ |q t| * m := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (moments t ht) (abs_nonneg _)
    exact (abs_le.mp b).1
  rw [sum_neg_distrib, ← sum_mul] at h
  have h' := mul_le_mul_of_nonneg_right stop mass
  linarith

theorem zeroCylinder (cuts : Finset T) (q v : T → ℝ)
    (moments : ∀ t ∈ cuts, |v t| ≤ 0) :
    ∑ t ∈ cuts, q t * v t = 0 := by
  apply sum_eq_zero
  intro t ht
  rw [abs_nonpos_iff.mp (moments t ht), mul_zero]

theorem excludesShift (indices : Finset I) (leaves : I → Finset A)
    (cost : I → A → ℝ) (prob : I → A → ℝ) (mix : I → ℝ)
    (hn : ∀ i ∈ indices, 0 ≤ mix i)
    (hp : ∀ i ∈ indices, ∀ a ∈ leaves i, 0 ≤ prob i a)
    (ok : ∀ i ∈ indices, ∀ a ∈ leaves i, 0 < prob i a → 0 ≤ cost i a)
    (shift : ℝ) (pos : 0 < shift) :
    ∑ i ∈ indices, mix i * (∑ a ∈ leaves i, prob i a * cost i a) ≠ -shift := by
  apply ne_of_gt
  apply lt_of_lt_of_le (neg_neg_of_pos pos)
  apply sum_nonneg
  intro i hi
  apply mul_nonneg (hn i hi)
  apply sum_nonneg
  intro a ha
  rcases (hp i hi a ha).eq_or_lt with zero | positive
  · rw [← zero, zero_mul]
  · exact mul_nonneg positive.le (ok i hi a ha positive)

#print axioms leaf
#print axioms zeroCylinder
#print axioms excludesShift

end ConditioningLowDegreeActivationFactors
