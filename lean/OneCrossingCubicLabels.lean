import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OneCrossingCubicLabels
open Finset

/-- Choose one tape per distinct output in a fixed later action record.
Each tape admits a set of earlier rows of weight at least rho. A single
row can serve at most q outputs by the common affine slice argument. -/
theorem representatives {A L : Type} [Fintype A] [Fintype L]
    (rel : L → A → Prop) [DecidableRel' : ∀ y a, Decidable (rel y a)]
    (w : A → ℝ) (ρ q R : ℝ)
    (pos : ∀ a, 0 ≤ w a) (budget : ∑ a, w a ≤ R) (hq : 0 ≤ q)
    (cover : ∀ y, ρ ≤ ∑ a, if rel y a then w a else 0)
    (slice : ∀ a, (((univ : Finset L).filter fun y => rel y a).card : ℝ) ≤ q) :
    (Fintype.card L : ℝ) * ρ ≤ q * R := by
  have col (a : A) : (∑ y, if rel y a then w a else 0) ≤ q * w a := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (slice a) (pos a)
  calc
    _ = ∑ _y : L, ρ := by simp
    _ ≤ ∑ y, ∑ a, if rel y a then w a else 0 := sum_le_sum fun y _ => cover y
    _ = ∑ a, ∑ y, if rel y a then w a else 0 := sum_comm
    _ ≤ ∑ a, q * w a := sum_le_sum fun a _ => col a
    _ ≤ q * R := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left budget hq

#print axioms representatives
end OneCrossingCubicLabels
