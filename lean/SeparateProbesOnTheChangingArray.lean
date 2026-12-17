import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-! Correlation with normalized Walsh rows after separate probe paths have
been joined. The basis columns can include a polarity or guess indicator. -/

namespace SeparateProbes

open Finset
variable {P I X : Type*} [Fintype P] [Fintype I] [Fintype X] [DecidableEq X]

theorem parse (χ : P → X → ℝ)
    (ortho : ∀ x y, ∑ p, χ p x * χ p y = if x = y then 1 else 0)
    (f : X → ℝ) :
    ∑ p, (∑ x, χ p x * f x)^2 = ∑ x, f x ^ 2 := by
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  calc
    _ = ∑ y, (∑ p, χ p x * χ p y) * (f x * f y) := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by simp [ortho]

theorem dimension (χ : P → X → ℝ)
    (ortho : ∀ x y, ∑ p, χ p x * χ p y = if x = y then 1 else 0)
    (f : I → X → ℝ) (hf : ∀ i, ∑ x, f i x ^ 2 ≤ 1)
    (a : P → I → ℝ) (ha : ∀ p, ∑ i, a p i ^ 2 ≤ 1) :
    (∑ p, ∑ x, χ p x * ∑ i, a p i * f i x)^2 ≤
      (Fintype.card P : ℝ) * Fintype.card I := by
  let b (p : P) (i : I) := ∑ x, χ p x * f i x
  have row (p : P) : (∑ x, χ p x * ∑ i, a p i * f i x) =
      ∑ i, a p i * b p i := by
    unfold b
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  have small : ∑ p, (∑ i, a p i * b p i)^2 ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ p, ∑ i, b p i ^ 2 := by
        apply sum_le_sum
        intro p _
        refine (sum_mul_sq_le_sq_mul_sq univ (a p) (b p)).trans ?_
        simpa using mul_le_mul_of_nonneg_right (ha p) (sum_nonneg
          (s := univ) (fun i _ => sq_nonneg (b p i)))
      _ ≤ ∑ _ : I, (1 : ℝ) := by
        rw [sum_comm]
        exact sum_le_sum (fun i _ => (parse χ ortho (f i)).trans_le (hf i))
      _ = _ := by simp
  simp_rw [row]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : P => (1 : ℝ))
    (fun p => ∑ i, a p i * b p i)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))

#print axioms parse
#print axioms dimension
end SeparateProbes
