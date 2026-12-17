import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace WalshConversation

open Finset

variable {I : Type*}

/-- A transcript tile has seed count m and exterior probability p.
    The two norms in the uniform sampling bound charge different
    budgets. Neither norm sees an uncharged choice of transcript. -/
theorem account (t : Finset I) (m p x y a : I → ℝ)
    (A B C D E J K : ℝ)
    (mass : ∑ i ∈ t, m i * p i = A)
    (columns : ∑ i ∈ t, p i ≤ B)
    (tiles : (t.card : ℝ) ≤ C)
    (hm : ∀ i ∈ t, 0 ≤ m i)
    (hp : ∀ i ∈ t, 0 ≤ p i)
    (hx : ∀ i ∈ t, (x i)^2 = m i * p i)
    (hy : ∀ i ∈ t, (y i)^2 = m i * p i * p i)
    (cost : ∀ i ∈ t, |a i| ≤ D * x i + E * y i + K * (m i * p i))
    (j : 0 ≤ J) (dj : D^2 * (C * A) ≤ J^2)
    {L : ℝ} (l : 0 ≤ L) (el : E^2 * (A * B) ≤ L^2) :
    ∑ i ∈ t, |a i| ≤ J + L + K * A := by
  have hmp : ∀ i ∈ t, 0 ≤ m i * p i := fun i hi => mul_nonneg (hm i hi) (hp i hi)
  have ha : 0 ≤ A := mass ▸ sum_nonneg hmp
  have tx : (∑ i ∈ t, x i)^2 ≤ C * A := by
    have q := sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) x
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at q
    rw [sum_congr rfl hx, mass] at q
    exact q.trans (mul_le_mul_of_nonneg_right tiles ha)
  have ty : (∑ i ∈ t, y i)^2 ≤ A * B := by
    have q := sum_sq_le_sum_mul_sum_of_sq_eq_mul t (r := y)
      (f := fun i => m i * p i) (g := p) hmp hp hy
    rw [mass] at q
    exact q.trans (mul_le_mul_of_nonneg_left columns ha)
  have xbd : D * ∑ i ∈ t, x i ≤ J := by
    have b : (D * ∑ i ∈ t, x i)^2 ≤ J^2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left tx (sq_nonneg _)).trans dj
    nlinarith
  have ybd : E * ∑ i ∈ t, y i ≤ L := by
    have b : (E * ∑ i ∈ t, y i)^2 ≤ L^2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left ty (sq_nonneg _)).trans el
    nlinarith
  have q := sum_le_sum cost
  simp only [sum_add_distrib, ← mul_sum, mass] at q
  exact q.trans (add_le_add_right (add_le_add xbd ybd) _)

#print axioms account

end WalshConversation
