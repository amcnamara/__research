import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Restrict the selected-character projection to a code of
pairwise distant choices of rows. A localized square has no
off-diagonal contribution on this code. -/

namespace AddressProducts
open Finset Matrix

variable {I J Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Y]

theorem cancel (e : Y ≃ Y) (f : Y → ℝ) (flip : ∀ y, f (e y) = -f y) :
    ∑ y, f y = 0 := by
  have h := Equiv.sum_comp e f
  rw [sum_congr (s₂ := univ) rfl (fun y _ => flip y), sum_neg_distrib] at h
  linarith

theorem price (U : Matrix I J ℝ) (V : Matrix J I ℝ)
    (score base slack : I → ℝ)
    (calibration : ∀ i, score i = base i)
    (nonneg : ∀ i, 0 ≤ slack i)
    (gap : ℝ) (pos : 0 < gap)
    (diag : ∀ i, (U*V) i i = score i - base i - gap - slack i)
    (off : ∀ i j, i ≠ j → (U*V) i j = 0) :
    Fintype.card I ≤ Fintype.card J := by
  have unit : IsUnit (U*V) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [show U*V = diagonal (fun i => (U*V) i i) by
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · rw [off i j h, diagonal_apply_ne _ h], det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    apply prod_ne_zero_iff.mpr
    intro i _
    rw [diag, calibration, sub_self, zero_sub]
    exact (sub_neg.mpr ((neg_neg_of_pos pos).trans_le (nonneg i))).ne
  rw [← rank_of_isUnit _ unit]
  exact le_trans (rank_mul_le_left _ _) (rank_le_card_width _)

#print axioms cancel
#print axioms price
end AddressProducts
