import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SingleReply

open Finset

variable {I : Type*}

/-- In an eigenbasis of T the weights are the sums of the squared
    moduli of the solution entries. A binding floor costs one per
    dimension. The rightmost term is the total input purity. -/
theorem floor_cost [Fintype I] (t : I → ℝ) (w : I → I → ℝ)
    (floor : ∀ i, 1 ≤ t i)
    (weights : ∀ i j, 0 ≤ w i j)
    (symm : ∀ i j, w i j = w j i)
    (stationary : ∀ i, 1 < t i → 2 * ∑ j, w i j = 1) :
    ∑ i, t i ^ 2 ≤ (Fintype.card I : ℝ) +
      ∑ i, ∑ j, (t i + t j) ^ 2 * w i j := by
  have diag : ∀ i, t i ^ 2 ≤ 1 + 2 * ∑ j, t i ^ 2 * w i j := by
    intro i
    by_cases h : 1 < t i
    · rw [← mul_sum, mul_left_comm, stationary i h, mul_one]
      linarith
    · have he : t i = 1 := le_antisymm (le_of_not_gt h) (floor i)
      rw [he, one_pow]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (sum_nonneg fun j _ => mul_nonneg zero_le_one (weights i j)))
  have swap : (∑ i, ∑ j, t j ^ 2 * w i j) = ∑ i, ∑ j, t i ^ 2 * w i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [symm i j]
  have both : (∑ i, ∑ j, (t i ^ 2 * w i j + t j ^ 2 * w i j)) ≤
      ∑ i, ∑ j, (t i + t j) ^ 2 * w i j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← add_mul]
    have hi : 0 ≤ t i := by linarith [floor i]
    have hj : 0 ≤ t j := by linarith [floor j]
    apply mul_le_mul_of_nonneg_right _ (weights i j)
    nlinarith [mul_nonneg hi hj]
  simp only [sum_add_distrib] at both
  rw [swap, ← two_mul] at both
  refine (sum_le_sum (s := univ) (fun i _ => diag i)).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
  simp only [← mul_sum] at both
  exact add_le_add le_rfl both

/-- The weights can be fractional spectral masses of POVM effects.
    The exponent doubles with each Cauchy step. -/
theorem spectral_cost (s : Finset I) (w x : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (j : ℕ) :
    (∑ i ∈ s, w i * x i) ^ (2 ^ j : ℕ) ≤
      (∑ i ∈ s, w i) ^ (2 ^ j - 1 : ℕ) *
      ∑ i ∈ s, w i * x i ^ (2 ^ j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have c := sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (r := fun i => w i * x i ^ (2 ^ j : ℕ))
      (f := w) (g := fun i => w i * (x i ^ (2 ^ j : ℕ)) ^ 2)
      hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i _ => by ring)
    have pos := sum_nonneg hw
    have pos2 := sum_nonneg (s := s) (fun i hi => mul_nonneg (hw i hi) (hx i hi))
    rw [pow_succ 2 j, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg pos2 _) ih 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← pow_mul, ← pow_succ]
    have hj : 0 < 2^j := by positivity
    rw [show (2^j - 1)*2 + 1 = 2^j*2 - 1 by omega]
    simp_rw [pow_mul]

#print axioms SingleReply.floor_cost
#print axioms SingleReply.spectral_cost

end SingleReply
