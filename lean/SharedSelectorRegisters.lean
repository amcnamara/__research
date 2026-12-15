import Mathlib.Tactic

namespace SharedSelectorRegisters
open Finset

/-- At an occupied node, omitting the one-element samples pays for
    the entire remaining singleton score out of the empty children. -/
theorem singleton (s o N : ℝ) (o_pos : 0 < o) (so : s ≤ o) (oN : o ≤ N) :
    s / o - s / N ≤ 1 - o / N := by
  have : 0 < N := o_pos.trans_le oN
  have eq : s / o - s / N = (s/o) * (1-o/N) := by field_simp; ring
  rw [eq]
  exact mul_le_of_le_one_left (sub_nonneg.mpr ((div_le_one this).2 oN))
    ((div_le_one o_pos).2 so)

/-- If an arrival is late then the first K-1 positions contain at
    least K-i misses. p is an arbitrary finite law on orderings. -/
theorem misses {α : Type} (S : Finset α) (p y : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hy : ∀ x, 0 ≤ y x)
    (late : α → Prop) [DecidablePred late] (K i J m : ℝ)
    (ij : i ≤ J) (jk : J < K) (hit : ∀ x, late x → K - i ≤ y x)
    (mean : ∑ x ∈ S, p x * y x = (K-1)*m) :
    ∑ x ∈ S, (if late x then p x else 0) ≤ (K-1)*m / (K-J) := by
  apply (le_div_iff₀ (sub_pos.mpr jk)).2
  rw [sum_mul, ← mean]
  apply sum_le_sum
  intro x _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left ((sub_le_sub_left ij K).trans (hit x h)) (hp x)
  · rw [zero_mul]
    exact mul_nonneg (hp x) (hy x)

/-- A single score bound covers prefixes of every length, including
    extinction. H is the probability of reaching an occupied node. -/
theorem levels (b : ℕ) (H S : ℕ → ℝ) (a e : ℝ) (ha : 0 ≤ a)
    (h0 : H 0 ≤ 1) (hb : 0 ≤ H b)
    (cost : ∀ i < b, S i ≤ a * (H i - H (i+1)) + e) :
    ∑ i ∈ range b, S i ≤ a + b * e := by
  have h := sum_le_sum (s := range b) (fun i hi => cost i (mem_range.mp hi))
  rw [sum_add_distrib, ← mul_sum, sum_range_sub', sum_const, card_range, nsmul_eq_mul] at h
  exact h.trans (add_le_add_right (by nlinarith : a * (H 0 - H b) ≤ a) _)

/-- Charge the cost of the table, all regional tests, and the gap
    amplification against the original witness size v. -/
theorem slope (c v d a B : ℝ) (h : c < B)
    (safe : a * c < B - c)
    (rate : c * (v + d) < B * d) :
    a * (c / (B - c)) < 1 ∧ v * (c / (B - c)) < d := by
  rw [← mul_div_assoc, ← mul_div_assoc]
  constructor
  · exact (div_lt_one (sub_pos.mpr h)).2 safe
  · apply (div_lt_iff₀ (sub_pos.mpr h)).2
    linarith

end SharedSelectorRegisters
