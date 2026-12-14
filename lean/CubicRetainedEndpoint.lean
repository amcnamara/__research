import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace CubicRetainedEndpoint
open Finset

/-- The real kernel W reproduces the endpoint of every degree-k polynomial
    on the n+1 grid. The input F contains *vector* coefficients, with their
    total norm charged by the contractive physical experiment. -/
theorem endpoint {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] (o : I) (r : ℝ) (hr : r < 1)
    (W : I → ℝ) (F : I → E) (v : E)
    (diag : W o = 1 - r)
    (row : ∑ j, W j ^ 2 = 1-r)
    (contraction : ∑ j, ‖F j‖ ^ 2 ≤ 1)
    (reproduce : ∑ j, W j • F j = (1-r) • v) :
    (1-r) * ‖F o - v‖ ^ 2 ≤ r * (1 - ‖F o‖ ^ 2) := by
  let s := (univ : Finset I).erase o
  have pos : 0 < 1-r := by linarith
  have h : (∑ j ∈ s, W j • F j) = (1-r) • (v - F o) := by
    dsimp [s]
    rw [sum_erase_eq_sub (mem_univ o), reproduce, diag, smul_sub]
  have weights : (∑ j ∈ s, |W j| ^ 2) = (1-r)*r := by
    simp only [sq_abs, s]
    rw [sum_erase_eq_sub (mem_univ o), row, diag]
    ring
  have energy : (∑ j ∈ s, ‖F j‖ ^ 2) ≤ 1 - ‖F o‖ ^ 2 := by
    dsimp [s]
    rw [sum_erase_eq_sub (mem_univ o)]
    linarith
  have ns := norm_sum_le s (fun j => W j • F j)
  simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos pos, norm_sub_rev v (F o)] at ns
  have cs := (pow_le_pow_left₀ (mul_nonneg pos.le (norm_nonneg _)) ns 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun j => |W j|) (fun j => ‖F j‖))
  have es := mul_le_mul_of_nonneg_left energy
    (show 0 ≤ ∑ j ∈ s, |W j| ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  have final := cs.trans es
  rw [weights] at final
  apply le_of_mul_le_mul_left _ pos
  nlinarith

#print axioms endpoint
end CubicRetainedEndpoint
