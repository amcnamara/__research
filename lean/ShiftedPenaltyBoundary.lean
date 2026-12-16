import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Control a step on the whole left system, including the shared bridge bit.
The scalar coefficients bound block norms. Their stationary vector is public.
A separate triangle estimate charges only the outgoing boundary at each step.
-/

namespace ShiftedPenaltyBoundary
open Finset
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]

theorem blocks (T : I → I → E → E) (K : I → I → ℝ) (d : I → ℝ)
    (f : ℕ → I → E)
    (step : ∀ m i, f (m+1) i = ∑ j, T i j (f m j))
    (control : ∀ i j v, ‖T i j v‖ ≤ K i j * ‖v‖)
    (pos : ∀ i j, 0 ≤ K i j)
    (stationary : ∀ i, ∑ j, K i j * d j = d i)
    (base : ∀ i, ‖f 0 i‖ ≤ d i) :
    ∀ m i, ‖f m i‖ ≤ d i := by
  intro m
  induction m with
  | zero => exact base
  | succ m ih =>
    intro i
    rw [step]
    refine (norm_sum_le _ _).trans ?_
    nth_rw 1 [← stationary i]
    exact sum_le_sum fun j _ =>
      (control i j (f m j)).trans (mul_le_mul_of_nonneg_left (ih j) (pos i j))

theorem leakage (f : ℕ → E) (R : E → E) (incoming : ℕ → E)
    (base : f 0 = 0) (contract : ∀ v, ‖R v‖ ≤ ‖v‖)
    (step : ∀ m, f (m+1) = R (f m) + incoming m)
    (b : ℝ) (cost : ∀ m, ‖incoming m‖ ≤ b) :
    ∀ m : ℕ, ‖f m‖ ≤ m*b := by
  intro m
  induction m with
  | zero => simp [base]
  | succ m ih =>
    rw [step, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((contract _).trans ih) (cost _))

theorem shell (edges components bulk : ℕ)
    (rank : 4*bulk ≥ 3*edges)
    (single : bulk ≥ 2*components) :
    16*bulk ≥ 4*edges + 20*components := by
  omega

#print axioms blocks
#print axioms leakage
#print axioms shell
end ShiftedPenaltyBoundary
