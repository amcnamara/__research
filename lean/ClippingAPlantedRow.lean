import Mathlib.Tactic

open Finset
open scoped symmDiff

namespace RestrictedPlanting

private theorem growth {α : Type} [DecidableEq α] (U W : Finset α) :
    (U ∆ W).card ≤ U.card + W.card := by
  have h : U ∆ W ⊆ U ∪ W := by
    intro x hx
    simp only [Finset.mem_symmDiff] at hx
    simp only [mem_union]
    tauto
  exact (card_le_card h).trans (card_union_le _ _)

/-- Only a narrow band of cut characters contributes after weighting the
    violation count by the retained column set. -/
theorem survivingBand {α ι : Type} [DecidableEq α] [Fintype ι]
    (star : ι → Finset α) (sigma : ι → ℝ) (mass : Finset α → ℝ)
    (cut : Finset α → Prop) (D : ℕ)
    (arity : ∀ i, (star i).card ≤ 3)
    (closed : ∀ i T, cut (T ∆ star i) → cut T)
    (supported : ∀ T, mass T ≠ 0 → cut T ∧ T.card ≤ D)
    (perfect : ∀ i T, (T ∪ star i).card ≤ D → mass T = sigma i * mass (T ∆ star i))
    (S : Finset α)
    (live : (∑ i, (mass S - sigma i * mass (S ∆ star i))) ≠ 0) :
    cut S ∧ D < S.card + 3 ∧ S.card ≤ D + 3 := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero live
  have h := arity i
  have low : D < S.card + 3 := by
    by_contra! hsmall
    have hu := card_union_le S (star i)
    exact hi (sub_eq_zero.mpr (perfect i S (by omega)))
  by_cases hzero : mass S = 0
  · have hn : mass (S ∆ star i) ≠ 0 := by
      intro he
      exact hi (by rw [he, hzero, mul_zero, sub_zero])
    obtain ⟨hcut, hD⟩ := supported _ hn
    have hu := growth (S ∆ star i) (star i)
    rw [symmDiff_symmDiff_cancel_right] at hu
    exact ⟨closed _ _ hcut, low, by omega⟩
  · obtain ⟨hcut, hD⟩ := supported _ hzero
    exact ⟨hcut, low, by omega⟩

/-- Costs are normalized by the number of predicates. The retained factors
    have a common lower bound and discarded factors have small coefficients. -/
theorem clipped {ι : Type} (S : Finset ι) (w y : ι → ℝ) (keep : ι → Prop)
    (rho eta peak price tail : ℝ)
    (weights : ∀ i ∈ S, 0 ≤ w i)
    (one : ∑ i ∈ S, w i ≤ 1)
    (small : ∀ i ∈ S, keep i → -price ≤ y i)
    (rare : ∀ i ∈ S, ¬keep i → w i ≤ rho ∧ -peak ≤ y i)
    (hp : 0 ≤ price) (hm : 0 ≤ peak) (hr : 0 ≤ rho)
    (ht : 0 ≤ eta)
    (gap : tail + price + S.card * rho * peak < eta / 2)
    (mass cost : ℝ) (positive : 1/2 ≤ mass) (band : cost ≤ tail)
    (row : ∑ i ∈ S, w i * y i = cost - eta * mass) : False := by
  have bound : ∑ i ∈ S, (w i * (-price) - rho * peak) ≤ ∑ i ∈ S, w i * y i := by
    apply sum_le_sum
    intro i hi
    have hwi := weights i hi
    by_cases good : keep i
    · exact (sub_le_self _ (mul_nonneg hr hm)).trans
        (mul_le_mul_of_nonneg_left (small i hi good) hwi)
    · obtain ⟨r, y'⟩ := rare i hi good
      have b1 := mul_le_mul_of_nonneg_left y' hwi
      have b2 := mul_le_mul_of_nonneg_right r hm
      linarith [mul_nonneg hwi hp]
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, row] at bound
  linarith [mul_le_mul_of_nonneg_right one hp, mul_le_mul_of_nonneg_left positive ht]

#print axioms survivingBand
#print axioms clipped

end RestrictedPlanting
