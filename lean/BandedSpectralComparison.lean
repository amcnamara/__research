import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The real inner product can be the real part of a complex one.
Q is the higher cutoff on an integer local energy, W the previous
cutoff. A single H step cannot jump over the intervening level.
The incoming x attains the largest Q overlap in the low H sector. -/
namespace BandedSpectralComparison
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem step (H Q W : E →L[ℝ] E) (x : E) (M j c : ℝ)
    (gap : c ≤ j)
    (low : ‖Q (H x)‖ ≤ c * ‖Q x‖)
    (high : j * ‖Q x‖ ^ 2 ≤ ⟪Q x, H (Q x)⟫)
    (orth : ∀ y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫)
    (band : Q (H x) = Q (H (W x)))
    (bound : ∀ y, ‖Q (H y)‖ ≤ M * ‖y‖)
    (split : ‖W x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖W x - Q x‖ ^ 2) :
    (M ^ 2 + (j - c) ^ 2) * ‖Q x‖ ^ 2 ≤ M ^ 2 * ‖W x‖ ^ 2 := by
  have lower : j * ‖Q x‖ ≤ ‖Q (H (Q x))‖ := by
    rcases (norm_nonneg (Q x)).eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_left _ h
    calc
      _ = j * ‖Q x‖ ^ 2 := by ring
      _ ≤ ⟪Q x, H (Q x)⟫ := high
      _ = ⟪Q x, Q (H (Q x))⟫ := (orth _).symm
      _ ≤ _ := real_inner_le_norm _ _
  have bridge : Q (H (Q x)) = Q (H x) - Q (H (W x - Q x)) := by
    rw [band, map_sub, map_sub, sub_sub_cancel]
  have edge : (j-c) * ‖Q x‖ ≤ M * ‖W x - Q x‖ := by
    rw [bridge] at lower
    have h := (lower.trans (norm_sub_le _ _)).trans
        (add_le_add low (bound (W x - Q x)))
    linarith
  have sq := mul_self_le_mul_self (mul_nonneg (sub_nonneg.mpr gap) (norm_nonneg _)) edge
  rw [split]
  linarith

#print axioms step

end BandedSpectralComparison
