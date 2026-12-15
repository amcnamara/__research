import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MemoryChannelPower

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem exactNorm (n : ℕ) (a : A) : ‖n • a‖ = (n:ℝ) * ‖a‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

theorem remainder (n : ℕ) (a : A) (h : (n:ℝ)*‖a‖ ≤ 1) :
    ‖(1+a)^n - 1 - n • a‖ ≤ ((n:ℝ)*‖a‖)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have hp : 0 ≤ ‖a‖ := norm_nonneg _
    have hn : 0 ≤ (n:ℝ)*‖a‖ := mul_nonneg (Nat.cast_nonneg n) hp
    have hh : (n:ℝ)*‖a‖ ≤ 1 := by nlinarith
    have hrem := ih hh
    have hpow : ‖(1+a)^n - 1‖ ≤ 2*((n:ℝ)*‖a‖) := by
      have hh' := norm_sub_norm_le ((1+a)^n - 1) (n • a)
      rw [exactNorm] at hh'
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hh)]
    have step : (1+a)^(n+1) - 1 - (n+1) • a =
        ((1+a)^n - 1 - n • a) + ((1+a)^n - 1)*a := by
      rw [pow_succ, add_smul, one_smul, mul_add, mul_one, sub_mul, one_mul]
      abel
    rw [step]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hrem ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hpow hp))).trans ?_
    nlinarith [sq_nonneg ‖a‖]

/-- At this scale, higher powers cannot cancel the first-order displacement. -/
theorem amplify (n : ℕ) (a : A) (lo : 1/8 ≤ (n:ℝ)*‖a‖) (hi : (n:ℝ)*‖a‖ ≤ 1/4) :
    1/16 ≤ ‖(1+a)^n-1‖ := by
  have lower := norm_sub_norm_le (n • a) ((1+a)^n-1)
  rw [exactNorm, norm_sub_rev (n • a)] at lower
  have err := remainder n a (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

end MemoryChannelPower
#print axioms MemoryChannelPower.remainder
#print axioms MemoryChannelPower.amplify
