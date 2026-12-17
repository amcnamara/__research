import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

namespace ReservedRows

open Finset

variable {X Q : Type*} [Fintype X] [Fintype Q]

/-- After fixing a report and all exposed matrices, take the product of
the two surviving posterior marginals. The test row for each old word
may depend on that word as well as the fixed data. -/
theorem posterior (p : X → ℝ) (g : Q → ℝ) (r : X → Q → ℝ) (a b L : ℝ)
    (nonneg : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1) (cap : ∀ x, p x ≤ a)
    (cost : ∑ q, (g q)^2 ≤ b) (hL : 0 ≤ L)
    (orth : ∀ x y, x ≠ y → ∑ q, r x q * r y q = 0)
    (norm : ∀ x, ∑ q, (r x q)^2 ≤ L) :
    (∑ q, g q * ∑ x, p x * r x q)^2 ≤ b * (a * L) := by
  classical
  let w := fun q => ∑ x, p x * r x q
  have h : ∀ x, ∑ q, r x q * w q ≤ a * L := by
    intro x
    calc
      ∑ q, r x q * w q = ∑ y, p y * ∑ q, r x q * r y q := by
        simp only [w, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun q _ =>
          mul_left_comm (r x q) (p y) (r y q)
      _ = p x * ∑ q, (r x q)^2 := by
        rw [sum_eq_single x]
        · simp only [sq]
        · intro y _ hy
          rw [orth x y (Ne.symm hy), mul_zero]
        · simp
      _ ≤ a * L := (mul_le_mul_of_nonneg_left (norm x) (nonneg x)).trans
          (mul_le_mul_of_nonneg_right (cap x) hL)
  have hw : ∑ q, (w q)^2 ≤ a * L := by
    calc
      ∑ q, (w q)^2 = ∑ x, p x * ∑ q, r x q * w q := by
        simp only [sq, mul_sum, ← mul_assoc]
        rw [sum_comm (s := (univ : Finset X))]
        exact sum_congr rfl fun q _ => by rw [← sum_mul]
      _ ≤ ∑ x, p x * (a * L) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (nonneg x)
      _ = a * L := by rw [← sum_mul, mass, one_mul]
  exact (sum_mul_sq_le_sq_mul_sq univ g w).trans
    (mul_le_mul cost hw (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans cost))

#print axioms posterior

end ReservedRows
