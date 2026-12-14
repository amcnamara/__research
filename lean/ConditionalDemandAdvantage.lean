import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ConditionalDemandAdvantage

/-- One orientation suffices. Exchange indices for the other one.
The discarded subprobabilities need not themselves agree. -/
theorem change (p₀ p₁ u₀ u₁ d₀ d₁ a : ℝ)
    (zero : p₀ ≤ (1-d₀)*u₀ + d₀)
    (one : (1-d₁)*u₁ ≤ p₁)
    (short : p₁-p₀ ≤ a) (lo : 0 ≤ u₀) (hi : u₁ ≤ 1) :
    (1-min d₀ d₁)*(u₁-u₀) ≤ a + max d₀ d₁ := by
  rcases le_total d₀ d₁ with h|h
  · rw [min_eq_left h, max_eq_right h]
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)]
  · rw [min_eq_right h, max_eq_left h]
    linarith [mul_nonneg (sub_nonneg.mpr h) lo]

/-- Each term fᵢ bounds the conditional probability of a further call.
The conditional success cᵢ of the original solver can lose at most fᵢ/2
when that branch stops with an independent fair bit. -/
theorem furtherCall (p₀ p₁ u₀ u₁ d₀ d₁ a η f₀ f₁ c₀ c₁ : ℝ)
    (zero : p₀ ≤ (1-d₀)*u₀ + d₀)
    (one : (1-d₁)*u₁ ≤ p₁)
    (short : p₁-p₀ ≤ a) (lo : 0 ≤ u₀) (hi : u₁ ≤ 1)
    (pos : min d₀ d₁ < 1)
    (price : a + max d₀ d₁ ≤ (1-min d₀ d₁)*η)
    (fair₀ : c₀ ≤ 1-u₀ + f₀/2)
    (fair₁ : c₁ ≤ u₁ + f₁/2) :
    c₀+c₁-1-η ≤ (f₀+f₁)/2 := by
  have h := (change p₀ p₁ u₀ u₁ d₀ d₁ a zero one short lo hi).trans price
  have cap := le_of_mul_le_mul_left h (sub_pos.mpr pos)
  linarith

#print axioms change
#print axioms furtherCall

end ConditionalDemandAdvantage
