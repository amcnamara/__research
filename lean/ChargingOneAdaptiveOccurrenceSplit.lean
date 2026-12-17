import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! One conditional step of the real squared-norm accounting.
At each history, the coefficients at the two constant choices form
the previous table. The remaining choices are charged to the step. -/

namespace AdaptiveOccurrence
open Finset

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U]

theorem orthogonal (χ : V → U → ℝ) (n : ℝ)
    (h : ∀ a b, ∑ s, χ s a * χ s b = if a = b then n else 0)
    (c : U → ℝ) :
    ∑ s, (∑ a, χ s a * c a)^2 = n * ∑ a, (c a)^2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  have k (b : U) : ∑ s, χ s b * c b * (χ s a * c a) =
      (if a = b then n else 0)* (c a * c b) := by
    rw [← h, sum_mul]
    apply sum_congr rfl
    intro s _
    ring
  simp_rw [k]
  simp

theorem charge (χ : V → U → ℝ) (n : ℝ)
    (h : ∀ a b, ∑ s, χ s a * χ s b = if a = b then n else 0)
    (c : W → U → ℝ) (constant : Finset U) :
    ∑ s, ∑ w, (∑ a, χ s a * c w a)^2 =
       n * ((∑ w, ∑ a ∈ constant, (c w a)^2) +
            ∑ w, ∑ a ∈ constantᶜ, (c w a)^2) := by
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [orthogonal χ n h, sum_add_sum_compl]

#print axioms charge
end AdaptiveOccurrence
