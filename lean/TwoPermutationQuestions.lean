import Mathlib.Tactic

/- Finite estimates for the correlation readout on a single cycle.
   Only a total mass bound is used on the compressed matrix. -/
namespace TwoPermutationQuestions
open Finset

/-- A real signed test against a unit half-chord pays at most the mean
    of the two diagonal charges. -/
theorem chord (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c^2 ≤ a*b) : c ≤ (a+b)/2 := by
  by_contra! h
  have f : 0 ≤ (a+b)/2 := by positivity
  nlinarith only [hc, sq_nonneg (a-b), mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (f.trans_lt h) f)]

/-- Expand a charge over both indices, including the prior registers. -/
theorem budget {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (f : ι → ℝ)
    (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1) :
    (∑ i, ∑ j, w i j * ((f i + f j)/2)) = ∑ i, f i := by
  have row : (∑ i, ∑ j, w i j*f i) = ∑ i, f i := by
    simp_rw [← sum_mul, hr, one_mul]
  have col : (∑ i, ∑ j, w i j*f j) = ∑ j, f j := by
    rw [sum_comm]
    simp_rw [← sum_mul, hc, one_mul]
  simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  rw [row, col]
  ring

/-- N antipodal entries. Each other coefficient is at most 1-g.
    Here x is the real part of the tested entry, s the sum of all
    antipodal real parts, t their mass, z the remaining absolute mass. -/
theorem antipode (N g x s t z score : ℝ) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (total : t + z ≤ N) (modulus : s ≤ t) (rest : s - x ≤ N - 1)
    (paid : score ≤ s + (1-g)*z) :
    g*(1-x) ≤ N-score := by
  have small : z ≤ N-s := by linarith only [modulus, total]
  linarith only [paid, mul_le_mul_of_nonneg_left small (sub_nonneg.mpr g1),
    mul_le_mul_of_nonneg_left rest g0]

theorem accuracy (N x d : ℝ)
    (error : 2*(1-x) ≤ N^3*d) (tiny : N^3*d ≤ 1/64) :
    Real.sqrt (2-2*x) ≤ 1/8 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · linarith only [error, tiny]

/-- The readout is a difference of expectations on two superpositions. -/
theorem read (cross actual plus minus : ℝ)
    (interfere : plus - minus = 2*actual)
    (close : |actual - cross| ≤ 1/8) :
    |(plus - minus) - 2*cross| ≤ 1/4 := by
  rw [interfere, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [close]

end TwoPermutationQuestions
