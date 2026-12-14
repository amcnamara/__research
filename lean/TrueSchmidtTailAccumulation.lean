import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace TrueSchmidtTailAccumulation

/-- Remove the accumulated additive allowance before squaring. -/
theorem step {e e' b c t : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (next : e' ^ 2 ≤ (e + c)^2 + t^2) :
    (max 0 (e' - (b+c)))^2 ≤ (max 0 (e-b))^2 + t^2 := by
  by_cases lo : e' ≤ b+c
  · rw [max_eq_left (sub_nonpos.mpr lo)]
    nlinarith [sq_nonneg (max 0 (e-b)), sq_nonneg t]
  rw [max_eq_right (by linarith : 0 ≤ e'-(b+c))]
  by_cases small : e ≤ b
  · rw [max_eq_left (sub_nonpos.mpr small)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ b+c)
      (by linarith : 0 ≤ e'-(b+c)),
      mul_nonneg (by linarith : 0 ≤ b-e) (by linarith : 0 ≤ b+e+2*c)]
  rw [max_eq_right (by linarith : 0 ≤ e-b)]
  by_cases near : e' ≤ e+c
  · nlinarith [sq_nonneg t, mul_nonneg (by linarith : 0 ≤ e+c-e')
      (by linarith : 0 ≤ (e-b)+(e'-(b+c)))]
  nlinarith [mul_nonneg (by linarith : 0 ≤ b+c)
    (by linarith : 0 ≤ e'-(e+c))]

/-- Zero tail covers any additive gate or rounding error. The other
steps may use unrelated ranks, bases and thresholds. -/
theorem total (e c t : ℕ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hc : ∀ i, 0 ≤ c i)
    (next : ∀ i, (e (i+1))^2 ≤ (e i + c i)^2 + (t i)^2)
    (n : ℕ) :
    e n ≤ e 0 + (∑ i ∈ Finset.range n, c i) +
      Real.sqrt (∑ i ∈ Finset.range n, (t i)^2) := by
  have accum : (max 0 (e n - (e 0 + ∑ i ∈ Finset.range n, c i)))^2 ≤
      ∑ i ∈ Finset.range n, (t i)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc]
      exact (step (he n) (add_nonneg (he 0)
        (Finset.sum_nonneg fun i _ => hc i)) (hc n) (next n)).trans
        (add_le_add_right ih _)
  exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans
    ((Real.le_sqrt (le_max_left _ _) (Finset.sum_nonneg fun i _ => sq_nonneg (t i))).2 accum))

#print axioms step
#print axioms total

end TrueSchmidtTailAccumulation
