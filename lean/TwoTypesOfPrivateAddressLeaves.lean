import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace TwoTypesOfPrivateAddressLeaves
open Finset

/-- Each class has a minority and a majority. Their product counts the
    missed pairs, even if one side of the class is empty. -/
theorem disagreements {I : Type*} [Fintype I] (a b : I → ℚ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i) :
    (∑ i, a i)^2 ≤ (Fintype.card I : ℚ) * ∑ i, a i * b i := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℚ)) a
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at c
  refine c.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) ?_)
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hb i) (ha i)
  · exact Nat.cast_nonneg _

/-- Keep one type, replace the other type with fresh uniform bits.
    Sum over both equally likely decisions without dividing by two.
    Only the choice that retains the character survives. -/
theorem keepOne {V : Type*} [Fintype V]
    (χ : V → ℚ) (f : V → V → ℚ) (balanced : ∑ v, χ v = 0) :
    (∑ v, ∑ w, ∑ z, χ v * (f v z + f z w)) =
      Fintype.card V * (∑ v, ∑ w, χ v * f v w) := by
  simp_rw [mul_add, sum_add_distrib]
  have blind : (∑ v, ∑ w, ∑ z, χ v * f z w) = 0 := by
    simp_rw [← mul_sum]
    rw [← sum_mul, balanced, zero_mul]
  rw [blind, add_zero]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]

#print axioms disagreements
#print axioms keepOne
end TwoTypesOfPrivateAddressLeaves
