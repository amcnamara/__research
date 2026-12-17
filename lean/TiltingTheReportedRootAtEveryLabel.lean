import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the main terms at one inserted root. The recurrence is for
Gaussian pair counts at even orders. The error estimate is uniform over
the arbitrary fixed quotient mask. -/
namespace TiltedRoot
open Finset

theorem excess (j : ℕ) (hj : 0 < j) (D : ℕ → ℝ)
    (positive : ∀ i ≤ j, 0 ≤ D i) (last : D (j+1) = 0)
    (recurrence : ∀ i ≤ j, (j : ℝ) * (2 * (i+1 : ℝ)) * D (i+1) =
      (2*j-2*(i : ℝ)) * (2*j-2*(i : ℝ)-1) * D i) :
    2 * j * (∑ i ∈ range (j+1), D i) ≤
       3 * ∑ i ∈ range (j+1), (2*j-2*(i : ℝ)) * D i := by
  have step : (∑ i ∈ range (j+1), (j : ℝ) * (2 * (i+1 : ℝ)) * D (i+1)) =
       ∑ i ∈ range (j+1), (j : ℝ) * (2 * (i : ℝ)) * D i := by
    let f := fun i : ℕ => (j : ℝ) * (2 * (i : ℝ)) * D i
    have a := sum_range_succ' f (j+1)
    rw [sum_range_succ f (j+1)] at a
    simp [f, last] at a
    exact a.symm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < j by exact_mod_cast hj)
  have cap : (∑ i ∈ range (j+1), (j : ℝ) * (2 * (i : ℝ)) * D i) ≤
      ∑ i ∈ range (j+1), 2*j * ((2*j-2*(i : ℝ)) * D i) := by
    rw [← step]
    apply sum_le_sum
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [recurrence i h]
    have u : (i : ℝ) ≤ j := by exact_mod_cast h
    have v : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have keep := mul_nonneg (show 0 ≤ 2*j-2*(i : ℝ) by linarith)
      (show 0 ≤ 2*(i : ℝ)+1 by linarith)
    linarith only [mul_nonneg keep (positive i h)]
  simp only [mul_sum]
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  have h := sub_nonneg.mpr cap
  rw [← sum_sub_distrib] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  ring

theorem divide (A B L e : ℝ) (hA : 0 < A) (hB : A ≤ 2*B)
    (hL : |L| ≤ 1) (N : ℝ)
    (mass : |B-A| ≤ e*A) (numerator : |N-L*A| ≤ e*A) :
    |N/B-L| ≤ 4*e := by
  have b : 0 < B := by linarith
  have charge : |L * (B-A)| ≤ e*A :=
    (abs_mul L (B-A)).le.trans ((mul_le_of_le_one_left (abs_nonneg _) hL).trans mass)
  have eps := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans mass) hA
  rw [div_sub' b.ne', mul_comm B L, abs_div, abs_of_pos b, div_le_iff₀ b]
  have bound := (abs_sub (N-L*A) (L*(B-A))).trans (add_le_add numerator charge)
  rw [show N-L*A-L*(B-A) = N-L*B by ring] at bound
  linarith only [bound, mul_le_mul_of_nonneg_left hB eps]

#print axioms excess
#print axioms divide
end TiltedRoot
