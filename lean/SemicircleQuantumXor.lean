import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The scalar loss after expanding a sign in the semicircle basis.
The moment and rounding construction is separate from these estimates. -/
namespace SemicircleQuantumXor

open Finset

theorem powerCost {x : ℝ} (hx : |x| ≤ 1) (j : ℕ) :
    1-x^j ≤ (j : ℝ)*(1-x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : x^j ≤ 1 := (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) hx)
    have h := mul_nonneg (sub_nonneg.mpr hj)
      (sub_nonneg.mpr ((le_abs_self _).trans hx))
    rw [pow_succ, Nat.cast_succ]
    nlinarith

theorem coefficient (ht : 3 < Real.pi) {a : ℝ} (ha : 0 < a) :
    (2 / Real.pi * (1/a+1/(a+2)))^2 * a^2 ≤ 2 := by
  have h : a/(a+2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu : 2 / Real.pi * (1/a+1/(a+2)) * a ≤ 4/3 := by
    rw [mul_assoc, add_mul, one_div_mul_cancel ha.ne', one_div_mul_eq_div]
    have hp : 2 / Real.pi ≤ 2/3 := by

      rw [div_le_div_iff₀ Real.pi_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    exact (mul_le_mul hp (show 1 + a/(a+2) ≤ 2 by linarith)
      (by positivity) (by norm_num)).trans (by norm_num)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hu 2).trans (by norm_num)

variable (w e : ℕ → ℝ) (δ : ℝ)

/-- w is the squared coefficient and e is the loss at each power. -/
theorem front (n : ℕ) (hd : 0 ≤ δ)
    (hw : ∀ j, 0 ≤ w j) (hc : ∀ j, w j * (j:ℝ)^2 ≤ 2)
    (he : ∀ j, e j ≤ (j:ℝ)*δ) :
    ∑ j ∈ Icc 1 n, w j * e j ≤ 2*δ*(1 + Real.log n) := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*δ by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
  refine (mul_le_mul_of_nonneg_left (he j) (hw j)).trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ hjp]
  nlinarith only [mul_le_mul_of_nonneg_right (hc j) hd]

theorem tail (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (hw : ∀ j, 0 ≤ w j) (hc : ∀ j, w j * (j:ℝ)^2 ≤ 2)
    (he : ∀ j, e j ≤ 2) :
    (∑ j ∈ Ico n m, w (j+1) * e (j+1)) + 4/(m:ℝ) ≤ 4/(n:ℝ) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [sum_Ico_succ_top h]
    have hm : 0 < (m:ℝ) := by exact_mod_cast (hn.trans_le h)
    have hi := hc (m+1)
    have hk := mul_le_mul_of_nonneg_left (he (m+1)) (hw (m+1))
    push_cast at hi ⊢
    have hs : w (m+1) * 2 ≤ 4/(m:ℝ) - 4/((m:ℝ)+1) := by
      rw [div_sub_div _ _ (ne_of_gt hm) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (hw (m+1)) hm.le, hw (m+1)]
    linarith

end SemicircleQuantumXor
