import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoPriorsAtOneWire
open Finset

/-- Index real and imaginary parts separately, with arbitrary zero Schmidt weights. -/
theorem reciprocal {ι : Type} [Fintype ι] (a b u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {C : ℝ} (ha : ∑ i, u i*v i*a i^2 ≤ C)
    (hb : ∑ i, u i*v i*b i^2 ≤ C) :
    ∑ i, ((u i*a i)^2 + (v i*b i)^2) ≤
      (∑ i, (u i*a i-v i*b i)^2) + 2*C := by
  have h := add_le_add ha hb
  rw [← sum_add_distrib] at h
  rw [two_mul]
  refine le_trans ?_ (add_le_add (le_refl _) h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [mul_nonneg (mul_nonneg (hu i) (hv i)) (sq_nonneg (a i - b i))]

/-- Subtract the vacuum response before pricing a first-degree test. -/
theorem vacuum {test gain c b0 b1 b2 m δ e : ℝ}
    (hc : 0 ≤ c)
    (bound : test ≤ c*b0 + 2*m*δ)
    (lower : gain + c*b2 ≤ test)
    (defect : b0-b1 ≤ e^2)
    (trunc : b1-b2 ≤ 2*δ) :
    gain ≤ 2*m*δ + c*(e^2 + 2*δ) := by
  linarith [mul_le_mul_of_nonneg_left (add_le_add defect trunc) hc]

end TwoPriorsAtOneWire
#print axioms TwoPriorsAtOneWire.reciprocal
#print axioms TwoPriorsAtOneWire.vacuum
