import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CubicErrorFourier
open Finset

/-- Frequencies outside the annihilator vanish.  Sparse support cancels
    the order of the vertical subspace in the error term. -/
theorem discrepancy {ι : Type*} (s : Finset ι) (hat wal : ι → ℝ)
    {q l v m n : ℝ} (hq : 0 < q) (hv : 0 ≤ v)
    (size : (s.card : ℝ) * l ≤ q) (cover : m ≤ l * v)
    (parseval : ∑ i ∈ s, hat i ^ 2 ≤ q * m)
    (gold : ∀ i ∈ s, wal i ^ 2 ≤ 4 * q)
    (identity : q * (n - m) = ∑ i ∈ s, hat i * wal i) :
    (n - m)^2 ≤ 4 * q * v := by
  have count : (s.card : ℝ) * m ≤ q * v := calc
    _ ≤ (s.card : ℝ) * (l * v) :=
      mul_le_mul_of_nonneg_left cover (by positivity)
    _ = (s.card : ℝ) * l * v := (mul_assoc _ _ _).symm
    _ ≤ q * v := mul_le_mul_of_nonneg_right size hv
  have wb : ∑ i ∈ s, wal i ^ 2 ≤ (s.card : ℝ) * (4*q) := by
    simpa only [sum_const, nsmul_eq_mul] using Finset.sum_le_sum gold
  apply le_of_mul_le_mul_left _ (show 0 < q^2 from by positivity)
  calc
    q^2 * (n - m)^2 = (∑ i ∈ s, hat i * wal i)^2 := by rw [← mul_pow, identity]
    _ ≤ (∑ i ∈ s, hat i ^ 2) * (∑ i ∈ s, wal i ^ 2) :=
      sum_mul_sq_le_sq_mul_sq s hat wal
    _ ≤ (q*m) * ((s.card : ℝ)*(4*q)) :=
      mul_le_mul parseval wb (sum_nonneg fun i _ => sq_nonneg _)
        (le_trans (sum_nonneg fun i _ => sq_nonneg _) parseval)
    _ = (4*q^2) * ((s.card : ℝ) * m) := by ring
    _ ≤ (4*q^2) * (q*v) := mul_le_mul_of_nonneg_left count (by positivity)
    _ = q^2 * (4*q*v) := by ring

#print axioms discrepancy
end CubicErrorFourier
