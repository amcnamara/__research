import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A, the masks in the recovered quotient. I, the nonzero changes. A
density on the balanced masks, measured relative to uniform on all A,
has some signs better than requested and some worse. This is the exact
nonnegative correction when the test on the full list passes. -/
namespace PublicCalibration

open Finset

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

def errorSum (χ : A → I → ℚ) (e : I → ℚ) (a : A) : ℚ :=
  ∑ i, e i * χ a i

def repaired (χ : A → I → ℚ) (e : I → ℚ) (w : A → ℚ) (a : A) : ℚ :=
  w a + (1 - errorSum χ e a / 2)^2

/-- Uniform sums are unnormalized. Orthogonality and the triangle
condition must hold on all masks, even though w may have small support. -/
theorem calibrate (χ : A → I → ℚ) (e : I → ℚ) (w : A → ℚ) (t : ℚ)
    (first : ∀ i, ∑ a, χ a i = 0)
    (second : ∀ i j, ∑ a, χ a i * χ a j = if i=j then (Fintype.card A : ℚ) else 0)
    (third : ∀ i j k, ∑ a, χ a i * χ a j * χ a k = 0)
    (nonneg : ∀ a, 0 ≤ w a)
    (mass : ∑ a, w a ≤ 2 * (Fintype.card A : ℚ))
    (corr : ∀ i, ∑ a, w a * χ a i = (Fintype.card A : ℚ) * (t + e i))
    (energy : ∑ i, (e i)^2 ≤ 1) :
    (∀ a, 0 ≤ repaired χ e w a) ∧
    (∑ a, repaired χ e w a ≤ 13/4 * (Fintype.card A : ℚ)) ∧
    (∀ i, ∑ a, repaired χ e w a * χ a i = (Fintype.card A : ℚ) * t) := by
  have zero : ∑ a, errorSum χ e a = 0 := by
    unfold errorSum
    rw [sum_comm]
    simp [← mul_sum, first]
  have linear (v : A → ℚ) :
      ∑ a, errorSum χ e a * v a = ∑ i, e i * ∑ a, χ a i * v a := by
    unfold errorSum
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [mul_sum]
  have one (i : I) : ∑ a, errorSum χ e a * χ a i = e i * (Fintype.card A : ℚ) := by
    rw [linear]
    simp [second]
  have square : ∑ a, errorSum χ e a ^ 2 =
      (∑ i, (e i)^2) * (Fintype.card A : ℚ) := by
    simp only [pow_two]
    rw [linear, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← one]
    congr 1
    exact sum_congr rfl fun a _ => mul_comm _ _
  have odd (i : I) : ∑ a, errorSum χ e a ^ 2 * χ a i = 0 := by
    simp only [pow_two, mul_assoc]
    rw [linear]
    refine sum_eq_zero fun j _ => ?_
    have step (a : A) : χ a j * (errorSum χ e a * χ a i) =
        errorSum χ e a * (χ a j * χ a i) := by ring
    simp only [step]
    rw [linear]
    simp [← mul_assoc, third]
  have expand (a : A) : repaired χ e w a =
      w a + 1 - errorSum χ e a + errorSum χ e a ^ 2 * (1/4) := by
    unfold repaired
    ring
  refine ⟨fun a => add_nonneg (nonneg a) (sq_nonneg _), ?_, ?_⟩
  · simp only [expand, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← sum_mul, zero, square]
    have pos : 0 ≤ (Fintype.card A : ℚ) := Nat.cast_nonneg _
    linarith only [mass, mul_le_mul_of_nonneg_right energy pos]
  · intro i
    have step (a : A) : repaired χ e w a * χ a i =
        w a * χ a i + χ a i - errorSum χ e a * χ a i +
        errorSum χ e a ^ 2 * χ a i * (1/4) := by rw [expand]; ring
    simp only [step, sum_add_distrib, sum_sub_distrib, corr, first, one, ← sum_mul, odd]
    ring

#print axioms PublicCalibration.calibrate

end PublicCalibration
