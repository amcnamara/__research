import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! First-outcome probabilities on one fixed input, before accepting a trial. -/
namespace NoisyMergedPrism

theorem legal (z p x : ℝ) (hz : 0 < z) (hp : z ≤ p)
    (hp' : p + z ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ p + z * (p - x) ∧ p + z * (p - x) ≤ 1 := by
  have a : 0 ≤ p - x + 1 := by linarith
  have b : 0 ≤ 1 - (p - x) := by linarith
  constructor
  · linarith [mul_nonneg hz.le a]
  · linarith [mul_nonneg hz.le b]

theorem correct (b z v u p x : ℝ) (h : b * z * v = u) :
    (1 - b) * ((1 - u) * p + u * x) +
    b * ((1 - (1 - b) * v) * p + (1 - b) * v * (p + z * (p - x))) = p := by
  rw [← h]
  ring

/-- A uniform proposed transcript contributes 8^d times its original
mass for each of 4^d possible transcripts, on the designated error set. -/
theorem votes (d : ℕ) (p : ℝ) :
    (4 : ℝ)^d * (2^d * p) = 8^d * p := by
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- Move z primary units to the marked floor, debiting U*z hot weight. -/
theorem reserve (U W z h₀ h₁ : ℝ) :
    U * (W + z) + (h₁ - U * z) = U * W + h₁ ∧
    U * (1 + W + z) + (h₀ + h₁ - U * z) = U * (1 + W) + (h₀ + h₁) := by
  constructor <;> ring

#print axioms legal
#print axioms correct
#print axioms votes
#print axioms reserve
end NoisyMergedPrism
