import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- Decouple the phase averaged over two independent copies of a square-root
   law. The final event is tested on their XOR. -/
namespace BiasedCubicCopies
open Finset

variable {ι : Type*} [Fintype ι]

private theorem variance (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    (∑ i, w i * x i)^2 ≤ ∑ i, w i * (x i)^2 := by
  let a := ∑ i, w i * x i
  have g : 0 ≤ ∑ i, (w i * x i^2 - (w i * x i) * (2*a) + w i * a^2) := by
    apply sum_nonneg
    intro i _
    nlinarith [mul_nonneg (hw i) (sq_nonneg (x i - a))]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h] at g
  change 0 ≤ (∑ i, w i * x i ^ 2) - a * (2*a) + 1 * a^2 at g
  change a^2 ≤ _
  linarith

private theorem second (w : ι → ℝ) (f : ι → ι → ℝ) :
    (∑ j, w j * (∑ i, w i * f i j)^2) =
      ∑ i, w i * ∑ k, w k * ∑ j, w j * (f i j * f k j) := by
  calc
    _ = ∑ j, ∑ i, ∑ k, w i * (w k * (w j * (f i j * f k j))) := by
      apply sum_congr rfl
      intro j _
      rw [pow_two, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_sum, mul_sum]

theorem decouple (w : ι → ℝ) (f g : ι → ι → ℝ) (δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (hc : ∀ i k, ∑ j, w j * (f i j * f k j) ≤ g i k + δ) :
    (∑ j, w j * ∑ i, w i * f i j)^2 ≤
      (∑ i, w i * ∑ k, w k * g i k) + δ := by
  apply le_trans (variance w (fun j => ∑ i, w i * f i j) hw h)
  rw [second]
  calc
    _ ≤ ∑ i, w i * ∑ k, w k * (g i k + δ) := by
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hc i k) (hw k))) (hw i))
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, h, one_mul]

#print axioms decouple
end BiasedCubicCopies
