import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
namespace AddingDifferentMarkedDirections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Apply on the underlying real Hilbert space of all matched tensor
coefficients off the vacuum. The two projections need not commute. -/
theorem paired (P Q : V → V) {g : ℝ}
    (gap : ∀ z, g * ‖z‖^2 ≤ ‖P z‖^2 + ‖Q z‖^2)
    (cp : ∀ u v, ‖P u - P v‖ ≤ ‖u - v‖)
    (cq : ∀ u v, ‖Q u - Q v‖ ≤ ‖u - v‖) (x y : V) :
    g * (‖x‖^2 + ‖y‖^2) ≤
      2 * ‖x-y‖^2 + 2 * ⟪P x,P y⟫ + 2 * ⟪Q x,Q y⟫ := by
  have p : ‖P x-P y‖^2 ≤ ‖x-y‖^2 := pow_le_pow_left₀ (norm_nonneg _) (cp x y) 2
  have q : ‖Q x-Q y‖^2 ≤ ‖x-y‖^2 := pow_le_pow_left₀ (norm_nonneg _) (cq x y) 2
  rw [norm_sub_sq_real] at p q
  linarith only [gap x, gap y, p, q]

/-- t is squared true error, u the unmatched budget. Each marked
overlap includes at most half that budget from nonmatched words. -/
theorem independent (P Q : V → V) {g t u d A B : ℝ} (hg : 0 ≤ g)
    (gap : ∀ z, g * ‖z‖^2 ≤ ‖P z‖^2 + ‖Q z‖^2)
    (cp : ∀ v w, ‖P v - P w‖ ≤ ‖v - w‖)
    (cq : ∀ v w, ‖Q v - Q w‖ ≤ ‖v - w‖) (x y : V)
    (agree : ‖x-y‖^2 ≤ t)
    (mass : d ≤ t + u + (‖x‖^2 + ‖y‖^2))
    (left : ⟪P x,P y⟫ ≤ A + u/2)
    (right : ⟪Q x,Q y⟫ ≤ B + u/2) :
    g*d ≤ (g+2)*(t+u) + 2*(A+B) := by
  linarith only [paired P Q gap cp cq x y, agree,
    mul_le_mul_of_nonneg_left mass hg, left, right]

#print axioms paired
#print axioms independent
end AddingDifferentMarkedDirections
