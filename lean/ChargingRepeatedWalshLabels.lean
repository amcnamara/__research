import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A row difference may use fewer than all coordinates of V. Each
Fourier label can then occur more than once in the table for interpolation.
The square root is charged before averaging over the row pairs. -/
namespace RepeatedLabels

open Finset

variable {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq Y]

private theorem pull (a : Y → ℝ) (f : Y → Y) (k : ℝ)
    (fiber : ∀ t, ∑ y, (if f y = t then (1 : ℝ) else 0) ≤ k^2)
    (parseval : ∑ t, a t ^ 2 ≤ 1) :
    ∑ y, |a (f y)| ^ 2 ≤ k^2 := by
  calc
    ∑ y, |a (f y)| ^ 2 =
        ∑ t, (a t)^2 * ∑ y, (if f y = t then (1 : ℝ) else 0) := by
      simp only [sq_abs, mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro y _
      simp
    _ ≤ ∑ t, (a t)^2 * k^2 := sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (fiber t) (sq_nonneg _)
    _ ≤ k^2 := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) parseval

theorem energy (a : I → Y → ℝ) (f : I → Y → Y) (k : I → ℝ)
    (hk : ∀ i, 0 ≤ k i)
    (fiber : ∀ i t, ∑ y, (if f i y = t then (1 : ℝ) else 0) ≤ k i ^ 2)
    (parseval : ∀ i, ∑ t, a i t ^ 2 ≤ 1) :
    ∑ y, (∑ i, |a i (f i y)|)^2 ≤ (∑ i, k i)^2 := by
  have bound i := pull (a i) (f i) (k i) (fiber i) (parseval i)
  have cross (i j : I) :
      ∑ y, |a i (f i y)| * |a j (f j y)| ≤ k i * k j := by
    have h := (sum_mul_sq_le_sq_mul_sq univ
      (fun y => |a i (f i y)|) (fun y => |a j (f j y)|)).trans
        (mul_le_mul (bound i) (bound j)
          (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [← mul_pow] at h
    nlinarith only [h, mul_nonneg (hk i) (hk j)]
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => cross j i

end RepeatedLabels
#print axioms RepeatedLabels.energy
