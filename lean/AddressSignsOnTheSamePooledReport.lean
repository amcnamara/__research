import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Each true label can use its own best row score in one common
   observation space. The trace pays for every observation class
   and for the dimension available inside that class. -/
namespace AddressSignsOnTheSamePooledReport

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ P : V → V → ℝ)
  (orth : ∀ i j, (∑ a, χ a i * χ a j) =
    if i = j then (Fintype.card V : ℝ) else 0)
  (proj : ∀ i, (∑ j, (P i j)^2) = P i i)

include orth proj in
theorem onOneRow (i : V) :
    (∑ a, (∑ j, P i j * χ a j)^2) =
      (Fintype.card V : ℝ) * P i i := by
  calc
    _ = ∑ j, ∑ k, P i j * P i k * ∑ a, χ a j * χ a k := by
      simp only [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      simp_rw [orth]
      rw [← proj, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [mul_ite, pow_two, mul_comm]

include orth proj in
theorem pooled (f : V → V → ℝ)
    (norm : ∀ a, (∑ i, (f a i)^2) ≤ (Fintype.card V : ℝ))
    (space : ∀ a j, (∑ i, f a i * P i j) = f a j) :
    (∑ a, (∑ j, f a j * χ a j)^2) ≤
      (Fintype.card V : ℝ)^2 * ∑ i, P i i := by
  have rewriteScore (a : V) :
      (∑ j, f a j * χ a j) = ∑ i, f a i * ∑ j, P i j * χ a j := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm (s := univ) (t := univ) (f := fun i j => f a i * P i j * χ a j)]
    simp_rw [← sum_mul, space]
  simp_rw [rewriteScore]
  calc
    _ ≤ ∑ a, (Fintype.card V : ℝ) * ∑ i, (∑ j, P i j * χ a j)^2 := by
      refine sum_le_sum fun a _ => ?_
      refine (sum_mul_sq_le_sq_mul_sq univ (f a) fun i => ∑ j, P i j * χ a j).trans ?_
      exact mul_le_mul_of_nonneg_right (norm a) (sum_nonneg fun i _ => sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_comm]
      simp_rw [onOneRow χ P orth proj, ← Finset.mul_sum]
      ring

#print axioms onOneRow
#print axioms pooled
end AddressSignsOnTheSamePooledReport
