import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GrowingPassiveParity
open Finset
variable {ι : Type*}

/-- Use zᵢ = -Iᵢ/2. Even character subsets vanish in the inner sum. -/
theorem expand (s : Finset ι) (z x : ι → ℝ) :
    (∏ i ∈ s, (1 + z i * (1 + -x i))) - (∏ i ∈ s, (1 + z i * (1 + x i))) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, z i) *
        ∑ u ∈ t.powerset, ((-1 : ℝ) ^ u.card - 1) * ∏ i ∈ u, x i := by
  rw [prod_one_add, prod_one_add, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← mul_sub, prod_one_add, prod_one_add,
      ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [prod_neg, sub_mul, one_mul]

/-- The absolute odd coefficient sum in a nonempty character cube. -/
theorem oddMass (s : Finset ι) (hs : s.Nonempty) :
    ∑ u ∈ s.powerset, (1 - (-1 : ℝ) ^ u.card) = 2 ^ s.card := by
  have h := prod_one_add (f := fun _ : ι => (-1 : ℝ)) s
  simp only [add_neg_cancel, prod_const, zero_pow hs.card_ne_zero] at h
  rw [sum_sub_distrib, ← h, sub_zero]
  simp

/-- Each nonempty t pays for |t| possible ranks, including zero. -/
theorem rankCost (s : Finset ι) :
    2 * (∑ t ∈ s.powerset, t.card) = s.card * 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have aux : (∑ t ∈ s.powerset, (insert i t).card) =
        ∑ t ∈ s.powerset, (t.card + 1) := by
      apply sum_congr rfl
      intro t ht
      exact card_insert_of_not_mem (not_mem_mono (mem_powerset.mp ht) hi)
    rw [sum_powerset_insert hi, aux, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
        card_powerset, card_insert_of_not_mem hi, pow_succ]
    nlinarith

#print axioms expand
#print axioms oddMass
#print axioms rankCost
end GrowingPassiveParity
