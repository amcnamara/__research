import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Realify the complex spaces so that inner products here are the real parts.
   In the zero-support extension the projections preserve only the distinguished
   trajectory. They need not preserve the propagated derivative vector. -/
open scoped RealInnerProductSpace

namespace NormPreservedAlongTheProtocol

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem transport (A : E →ₗ[ℝ] F) (bound : ∀ u, ‖A u‖ ≤ ‖u‖)
    (x v : E) (same : ‖A x‖ = ‖x‖) :
    ⟪A x, A v⟫ = ⟪x, v⟫ := by
  by_contra h
  have nz := sub_ne_zero.mpr h
  let t := (‖v‖^2+1) / (2*(⟪A x, A v⟫ - ⟪x, v⟫))
  have eq : 2 * (t * ⟪A x, A v⟫) - 2 * (t * ⟪x, v⟫) = ‖v‖^2 + 1 := by
    rw [← mul_sub, ← mul_sub, ← mul_assoc]
    unfold t
    field_simp
    ac_rfl
  have bad := pow_le_pow_left₀ (norm_nonneg _) (bound (t • x + v)) 2
  rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_left, norm_smul, norm_smul, same] at bad
  linarith only [eq, bad, sq_nonneg ‖A v‖]

/-- Pad the successive register spaces into one real Hilbert space.
    b is each local derivative applied to the true incoming vector. -/
theorem accumulate (A : ℕ → E →ₗ[ℝ] E) (x v b : ℕ → E)
    (bound : ∀ i u, ‖A i u‖ ≤ ‖u‖)
    (same : ∀ i, ‖A i (x i)‖ = ‖x i‖)
    (value : ∀ i, x (i+1) = A i (x i))
    (start : v 0 = 0)
    (productRule : ∀ i, v (i+1) = A i (v i) + b i) (n : ℕ) :
    ⟪x n, v n⟫ = ∑ i ∈ Finset.range n, ⟪x (i+1), b i⟫ := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Finset.sum_range_succ, productRule, inner_add_right, value,
        transport (A n) (bound n) (x n) (v n) (same n), ih]

#print axioms transport
#print axioms accumulate
end NormPreservedAlongTheProtocol
