import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

namespace HeraldedCollisionWalk
open Finset

/-- Use the underlying real space if the amplitudes are complex. For the
    unmarked projection P and refresh projection B, take U=(2P-I)(2B-I),
    Pz=z, w=(I-B)z and v=Pw. The overlap hypothesis then follows from
    ‖w‖² = re ⟪z,v⟫. No renormalization of v is required. -/
theorem phase_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E →ₗᵢ[ℝ] E) (v w z : E) {δ : ℝ} (pos : 0 < δ)
    (step : U w = w - (v + v)) (gap : δ * ‖z‖ ^ 2 ≤ ‖w‖ ^ 2)
    (overlap : ‖w‖ ^ 2 ≤ ‖z‖ * ‖v‖) (T : ℕ) :
    ‖∑ i ∈ range T, (U^i) v‖ ≤ ‖v‖ / Real.sqrt δ := by
  have tel (n : ℕ) : (∑ i ∈ range n, (U^i) v) + (∑ i ∈ range n, (U^i) v) =
      w - (U^n) w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_add_add_comm, ih, pow_succ]
      change _ = w - (U^n) (U w)
      rw [step, map_sub, map_add]
      abel
  have avg : ‖∑ i ∈ range T, (U^i) v‖ ≤ ‖w‖ := by
    have tr := norm_sub_le w ((U^T) w)
    rw [← tel T, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        (U^T).norm_map] at tr
    linarith
  refine avg.trans ((le_div_iff₀ (Real.sqrt_pos.mpr pos)).mpr ?_)
  have aux : Real.sqrt δ * ‖z‖ ≤ ‖w‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt pos.le]
    exact gap
  by_cases hw : ‖w‖ = 0
  · rw [hw, zero_mul]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ ((norm_nonneg w).lt_of_ne (Ne.symm hw))
  calc
    _ = Real.sqrt δ * ‖w‖ ^ 2 := by ring
    _ ≤ Real.sqrt δ * (‖z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left overlap (Real.sqrt_nonneg _)
    _ ≤ ‖w‖ * ‖v‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right aux (norm_nonneg _)

#print axioms phase_sum
end HeraldedCollisionWalk
