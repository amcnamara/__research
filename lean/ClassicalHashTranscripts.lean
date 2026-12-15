import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ClassicalHashTranscripts
open Finset

/-- Events indexed by four-element subsets of the sampled positions.
    The off-diagonal bound is needed even if two subsets overlap.
    Use q = 2 / N in the sample without replacement. -/
theorem pairMoment {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (p : ι → ℝ) (a : ι → κ → ℝ) (q : ℝ)
    (diag : ∀ j ∈ t, ∑ i ∈ s, p i * (a i j * a i j) ≤ q)
    (off : ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
      ∑ i ∈ s, p i * (a i j * a i k) ≤ q^2) :
    ∑ i ∈ s, p i * (∑ j ∈ t, a i j)^2 ≤ t.card * q + (t.card * q)^2 := by
  classical
  calc
    _ = ∑ j ∈ t, ∑ k ∈ t, ∑ i ∈ s, p i * (a i j * a i k) := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_comm
    _ ≤ ∑ j ∈ t, ∑ k ∈ t, ((if j = k then q else 0) + q^2) := by
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
      by_cases h : j = k
      · subst k
        rw [if_pos rfl]
        exact (diag j hj).trans (le_add_of_nonneg_right (sq_nonneg q))
      · rw [if_neg h, zero_add]
        exact off j hj k hk h
    _ = _ := by
      simp [sum_add_distrib]
      ring

/-- The indicator e of the event 2D >= M is allowed only where there
    are too many collisions to extract half the set by point deletions. -/
theorem many {ι : Type} (s : Finset ι) (p D e : ι → ℝ) (M : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (event : ∀ i ∈ s, e i = 0 ∨ (e i = 1 ∧ M ≤ 2 * D i))
    (hm : 0 ≤ M) :
    M^2 * (∑ i ∈ s, p i * e i) ≤ 4 * ∑ i ∈ s, p i * (D i)^2 := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (M^2), mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
  rcases event i hi with h|⟨h,h'⟩
  · rw [h, mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · rw [h, mul_one]
    nlinarith

#print axioms pairMoment
#print axioms many
end ClassicalHashTranscripts
