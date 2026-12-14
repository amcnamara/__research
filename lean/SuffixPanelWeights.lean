import Mathlib.Analysis.InnerProductSpace.Basic

namespace SuffixPanelWeights

/-- A row of a Hermitian idempotent gives the pointwise domination
    used on each column in its range. -/
theorem columnBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (row col : E) (coord : ℂ) (h : coord = inner row col) :
    ‖coord‖ ^ 2 ≤ ‖row‖ ^ 2 * ‖col‖ ^ 2 := by
  rw [h, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm row col) 2

/-- Each true input prefix may choose a different disagreement set. -/
theorem chargePanel {P S : Type*} [Fintype P]
    (joint : P → S → ℝ) (diag : P → ℝ) (tails : S → ℝ)
    (events : P → Finset S) (rho : ℝ)
    (hn : ∀ p, 0 ≤ diag p)
    (h : ∀ p s, joint p s ≤ diag p * tails s)
    (hm : ∀ p, (∑ s ∈ events p, tails s) ≤ rho) :
    (∑ p, ∑ s ∈ events p, joint p s) ≤ (∑ p, diag p) * rho := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  apply le_trans (Finset.sum_le_sum fun s (_ : s ∈ events p) => h p s)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hm p) (hn p)

#print axioms columnBound
#print axioms chargePanel

end SuffixPanelWeights
