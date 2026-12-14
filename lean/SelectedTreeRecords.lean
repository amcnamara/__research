import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- A selector of a private fixed tuple may reveal information through
   its choice. Bound the relative entropy to the reference mixture,
   including zero atoms, in natural units. -/
namespace SelectedTreeRecords

open Finset Real

variable {S Y T : Type*} [Fintype S] [Fintype Y] [Fintype T]

theorem disclosure (mass : S → Y → T → ℝ) (p : Y → ℝ) (q : S → T → ℝ)
    (hn : ∀ s y t, 0 ≤ mass s y t)
    (h : ∀ s y t, mass s y t ≤ p y * q s t) :
    let π := fun s => ∑ y, ∑ t, mass s y t
    (∑ s, ∑ y, ∑ t, mass s y t * log (mass s y t / (π s * (p y * q s t)))) ≤
      -∑ s, π s * log (π s) := by
  classical
  intro π
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro s _
  calc
    _ ≤ ∑ y, ∑ t, mass s y t * (-log (π s)) := by
      refine Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun t _ => ?_))
      rcases (hn s y t).eq_or_lt with h0 | hp
      · simp [← h0]
      have hz : 0 < p y * q s t := lt_of_lt_of_le hp (h s y t)
      have ha : 0 < π s := by
        apply lt_of_lt_of_le hp
        exact le_trans (single_le_sum (f := mass s y) (fun i _ => hn s y i) (mem_univ t))
          (single_le_sum (f := fun a => ∑ i, mass s a i)
            (fun a _ => sum_nonneg (fun i _ => hn s a i)) (mem_univ y))
      apply mul_le_mul_of_nonneg_left _ hp.le
      rw [← Real.log_inv]
      apply Real.log_le_log (div_pos hp (mul_pos ha hz))
      rw [div_le_iff₀ (mul_pos ha hz), ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      exact h s y t
    _ = _ := by
      simp only [← Finset.sum_mul]
      exact mul_neg _ _

#print axioms disclosure
end SelectedTreeRecords
