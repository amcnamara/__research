import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SelectedCells

open Finset

variable {I : Type*}

/-- A dyadic power of the first moment is bounded by the corresponding
    moment times the correct power of the number of selected cells. -/
theorem dyadic (s : Finset I) (x : I → ℝ) (j : ℕ) :
    (∑ i ∈ s, x i)^(2^j : ℕ) ≤
      (s.card : ℝ)^(2^j - 1 : ℕ) * ∑ i ∈ s, (x i)^(2^j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (0 : ℝ) ≤ (s.card : ℝ)^(2^j - 1 : ℕ) := by positivity
    have b := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
       (fun i => (x i)^(2^j : ℕ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at b
    by_cases hj : j = 0
    · subst j
      simpa using b
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hx : 0 ≤ (∑ i ∈ s, x i)^(2^(j+1) : ℕ) := by
      rw [pow_succ, pow_mul]
      exact sq_nonneg _
    rw [pow_succ 2 (j + 1), pow_mul]
    refine (pow_le_pow_left₀ hx ih 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← pow_mul, ← pow_succ]
    have p : 0 < 2^(j+1) := by positivity
    rw [show (2^(j+1) - 1)*2 + 1 = 2^(j+1)*2 - 1 by omega]
    simp_rw [pow_mul]

/-- On one exterior the selected transcript cells are disjoint. For
    p=2*2^j the sum on the right can be charged to all fixed dummy
    transcripts. There is only one factor for their aggregate budget. -/
theorem feedback (s : Finset I) (m yn v : I → ℝ) (j : ℕ)
    (mass : ∀ i ∈ s, 0 ≤ m i) (sq : ∀ i ∈ s, 0 ≤ yn i)
    (norm : ∀ i ∈ s, (v i)^2 = m i * yn i)
    {budget : ℝ} (paid : ∑ i ∈ s, (yn i)^(2^j : ℕ) ≤ budget) :
    (∑ i ∈ s, v i)^(2 * 2^j : ℕ) ≤
      (∑ i ∈ s, m i)^(2^j : ℕ) * ((s.card : ℝ)^(2^j-1 : ℕ) * budget) := by
  have c := sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := v) (f := m) (g := yn) mass sq norm
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) c _).trans ?_
  rw [mul_pow]
  have pos := sum_nonneg mass
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg pos _)
  exact (dyadic s yn j).trans (mul_le_mul_of_nonneg_left paid (by positivity))

#print axioms SelectedCells.feedback

end SelectedCells
