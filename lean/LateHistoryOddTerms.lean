import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/- Algebra used for the ordered response products. A subset records which
odd coordinates are evaluated on the exact degree-annihilating law. -/
namespace LateHistoryOddTerms

open Finset

variable {ι : Type}

/-- A monomial of insufficient total degree misses some clean odd coordinate. -/
theorem lowBlock (s : Finset ι) (d : ι → ℕ) {D n : ℕ}
    (budget : ∑ i ∈ s, d i ≤ n) (over : n < D * s.card) :
    ∃ i ∈ s, d i < D := by
  by_contra h
  have h' : ∀ i ∈ s, D ≤ d i := fun i hi => le_of_not_gt (fun hd => h ⟨i,hi,hd⟩)
  have enough : D * s.card ≤ ∑ i ∈ s, d i := by
    simpa only [sum_const, smul_eq_mul, mul_comm D] using sum_le_sum h'
  exact (not_le_of_gt over) (enough.trans budget)

/-- Every surviving choice pays for all its clean odd blocks.
Here n is twice the number of calls per response times the word length.
The bound applies in each order with no matrix commutation assumption. -/
theorem price [DecidableEq ι] (s : Finset ι) (mass : Finset ι → ℝ) (D n : ℕ) {b δ : ℝ}
    (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (size : ∀ t ∈ s.powerset, mass t ≤ δ ^ (s \ t).card)
    (kill : ∀ t ∈ s.powerset, n < D * t.card → mass t = 0) :
    ∑ t ∈ s.powerset, mass t ≤ b ^ n * ((b ^ D)⁻¹ + δ) ^ s.card := by
  have hpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have expand := prod_add (fun _ : ι => (b ^ D)⁻¹) (fun _ => δ) s
  simp only [prod_const] at expand
  rw [expand, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t ht
  rw [← mul_assoc, inv_pow, ← pow_mul, ← div_eq_mul_inv]
  by_cases h : n < D * t.card
  · rw [kill t ht h]
    exact mul_nonneg (div_nonneg (pow_nonneg hpos.le _) (pow_nonneg hpos.le _))
      (pow_nonneg hδ _)
  · have h1 : 1 ≤ b ^ n / b ^ (D * t.card) :=
      (one_le_div (pow_pos hpos _)).mpr (pow_le_pow_right₀ hb (le_of_not_gt h))
    exact (size t ht).trans (le_mul_of_one_le_left (pow_nonneg hδ _) h1)

#print axioms lowBlock
#print axioms price

end LateHistoryOddTerms
