import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite cost of tracking a binary cut on successive Gibbs half-steps. -/
namespace LocalPhaseHalfSteps

/-- A sign-free bound from the measured yes branch tested in the
    direction (1_A-p_mid) ψ. The last two hypotheses are the trace
    error and the stationary-vector hybrid, respectively. -/
theorem branch {r overlap h cross err hybrid : ℝ}
    (near : 1 / 2 ≤ overlap)
    (he : 0 ≤ err) (hy : 0 ≤ hybrid)
    (trace : r * overlap - (cross + r * h) ≤ err)
    (walk : cross + r * h ≤ hybrid) :
    r ≤ 2 * (err + hybrid) := by
  rcases le_total r 0 with hn | hn
  · linarith
  · nlinarith [mul_nonneg hn (sub_nonneg.mpr near)]

/-- Telescope both probability and energy. The dimensionless energy
    e is the global mean multiplied by the uniform mesh width. -/
theorem segment (p mid e cost : ℕ → ℝ) (n : ℕ)
    (curvature : ∀ i < n, p (i+1) - 2 * mid i + p i ≥ -(e i - e (i+1)) / 2)
    (paid : ∀ i < n, p (i+1) - mid i ≤ 2 * cost i) :
    p n - p 0 ≤ 4 * ∑ i ∈ Finset.range n, cost i + (e 0 - e n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih (fun i hi => curvature i (Nat.lt_succ_of_lt hi))
      (fun i hi => paid i (Nat.lt_succ_of_lt hi))
    linarith [curvature n (Nat.lt_succ_self n), paid n (Nat.lt_succ_self n)]

theorem total (p mid e cost : ℕ → ℝ) (n : ℕ)
    (curvature : ∀ i < n, p (i+1) - 2 * mid i + p i ≥ -(e i - e (i+1)) / 2)
    (paid : ∀ i < n, p (i+1) - mid i ≤ 2 * cost i)
    (switch : 99 / 100 ≤ p n - p 0)
    (mesh : e 0 - e n ≤ 1) :
    49 / 400 ≤ ∑ i ∈ Finset.range n, cost i := by
  linarith [segment p mid e cost n curvature paid]

#print axioms branch
#print axioms total
end LocalPhaseHalfSteps
