import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
A finite binary dual group is tested by the fraction of image spaces on
which a functional acts nontrivially. A large subgroup has mean active
fraction at least one quarter. Find a functional retaining enough
inactive entries as well. Then pay for the independent rank losses.
-/
namespace ShiftExclusions

open Finset

theorem split {A : Type*} [Add A] [Fintype A] [Nonempty A]
    (u : A → ℝ) (a : ℝ) (ha : 0 < a) (small : a ≤ 1/2)
    (lo : ∀ i, 0 ≤ u i)
    (tri : ∀ i j, u (i+j) ≤ u i + u j)
    (mass : 2*a*Fintype.card A ≤ ∑ i, (1-u i))
    (large : ∀ B : Finset A, (∀ i ∈ B, ∀ j ∈ B, i+j ∈ B) →
      a*Fintype.card A < (B.card : ℝ) → (B.card : ℝ)/4 ≤ ∑ i ∈ B, u i) :
    ∃ i, 1/4 ≤ u i ∧ u i ≤ 1-a := by
  classical
  by_contra bad
  let B := univ.filter fun i => u i ≤ 1-a
  have low (i : A) (hi : i ∈ B) : u i < 1/4 :=
    lt_of_not_ge fun h => bad ⟨i,h,(mem_filter.mp hi).2⟩
  have closed : ∀ i ∈ B, ∀ j ∈ B, i+j ∈ B := by
    intro i hi j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    linarith only [low i hi, low j hj, tri i j, small]
  have paid : ∑ i : A, (1-u i) ≤ ∑ i : A, (a + if u i ≤ 1-a then (1-a:ℝ) else 0) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [lo i]
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have size : a*Fintype.card A < (B.card : ℝ) := by
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, card_univ] at paid
    change _ ≤ (Fintype.card A : ℝ) * a + B.card * (1-a) at paid
    have weak : a * (Fintype.card A : ℝ) ≤ B.card := by
      have aux : 0 ≤ (B.card : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha.le
      linarith only [mass, paid, aux]
    have aux := mul_pos (lt_of_lt_of_le (mul_pos ha pos) weak) ha
    linarith only [mass, paid, aux]
  have nonempty : B.Nonempty := by
    have h := lt_trans (mul_pos ha pos) size
    exact card_pos.mp (by exact_mod_cast h)
  have total := sum_lt_sum_of_nonempty nonempty low
  rw [sum_const, nsmul_eq_mul] at total
  linarith only [large B closed size, total]

/-- Remaining positive part of log size. One step loses at most b of
log size, and its rank bill is at least r times the current log size. -/
theorem telescope (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (s cost : ℕ → ℝ) (n : ℕ) (last : s n = 0)
    (keep : ∀ i < n, s i - s (i+1) ≤ b)
    (paid : ∀ i < n, r * s i ≤ cost i)
    (nonneg : ∀ i, 0 ≤ s i) :
    r * (s 0)^2 ≤ 2 * b * ∑ i ∈ range n, cost i := by
  have step (i : ℕ) (hi : i < n) :
      r * (s i)^2 - r * (s (i+1))^2 ≤ 2*b*cost i := by
    have k := mul_le_mul_of_nonneg_left (keep i hi) (nonneg i)
    have diff := sq_nonneg (s i - s (i+1))
    have h : s i ^ 2 - s (i+1) ^ 2 ≤ 2 * b * s i := by
      linarith only [k,diff]
    linarith only [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_left (paid i hi) hb]
  have allSteps := sum_le_sum (s := range n) fun i hi => step i (mem_range.mp hi)
  rw [sum_range_sub', ← mul_sum, last] at allSteps
  simpa using allSteps

end ShiftExclusions

#print axioms ShiftExclusions.split
#print axioms ShiftExclusions.telescope
