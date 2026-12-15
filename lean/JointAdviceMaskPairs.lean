import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Real and imaginary parts are separate coordinates. The overlap assumption is
on the real part of the ordered operator product. No commutativity or
positivity of the individual responses is required.
-/
namespace JointAdviceMaskPairs
open Finset

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Pull the mask average inside the advice inner product before squaring. -/
theorem ordered (w : α → ℝ) (x : ι → ℝ) (y : α → ι → ℝ)
    (cap : α → α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (pairs : ∀ a b, ∑ i, y a i * y b i ≤ cap a b) :
    (∑ i, x i * ∑ a, w a * y a i)^2 ≤
      (∑ i, (x i)^2) * ∑ a, w a * ∑ b, w b * cap a b := by
  refine (sum_mul_sq_le_sq_mul_sq univ x fun i => ∑ a, w a * y a i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => sq_nonneg (x i))
  calc
    ∑ i, (∑ a, w a * y a i)^2 =
        ∑ a, w a * ∑ b, w b * ∑ i, y a i * y b i := by
      simp only [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (pairs a b) (hw b)) (hw a)

end JointAdviceMaskPairs
#print axioms JointAdviceMaskPairs.ordered
