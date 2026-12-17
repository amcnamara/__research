import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
A response can depend on the entire permutation and on the complement mask.
Summing over a balanced fibre is done before the parities are compared.
-/
open Finset
namespace OldSlice
variable {I J : Type*} [Fintype I] [Fintype J]

open scoped Classical in
theorem fold (image : I → J) (f : I → ℝ) (sign : J → ℝ)
    (g : J → ℝ) (mass : ℝ)
    (h : ∀ j, (∑ i ∈ univ.filter (fun i => image i = j), f i) = mass * g j) :
    (∑ i, f i * sign (image i)) = mass * ∑ j, g j * sign j := by
  calc
    _ = ∑ j, ∑ i ∈ univ.filter (fun i => image i = j), f i * sign (image i) := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← h, sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem undo (π : I ≃ I) (mask : I → Bool) (shift word : I → ℝ)
    (unit : ∀ i, shift i * shift i = 1) :
    (∏ i, (shift i * word (π.symm i)) ^ (if mask i = false then 0 else (1:ℕ))) *
      (∏ i, shift i ^ (if mask i = false then 0 else (1:ℕ)))
     = ∏ i, word i ^ (if mask (π i) = false then 0 else (1:ℕ)) := by
  rw [← prod_mul_distrib]
  symm
  refine Fintype.prod_equiv π _ _ ?_
  intro i
  simp only [Equiv.symm_apply_apply]
  split
  · simp
  · rw [pow_one, pow_one, pow_one, mul_right_comm, unit, one_mul]

theorem dual (a b c err : ℝ) (actual : 0 ≤ a)
    (observed : c ≤ -err) (test : b ≤ c + err/2) :
    err/2 ≤ a-b := by
  linarith

theorem witness (signal : I → ℝ) (gap bound : ℝ)
    (small : Fintype.card I * bound < gap)
    (h : gap ≤ ∑ i, signal i) :
    ∃ i, bound < signal i := by
  by_contra! hn
  have v := sum_le_sum (s := univ) (fun i _ => hn i)
  rw [sum_const, card_univ, nsmul_eq_mul] at v
  linarith

#print axioms fold
#print axioms undo
#print axioms dual
#print axioms witness
end OldSlice
