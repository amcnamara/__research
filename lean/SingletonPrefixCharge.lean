import Mathlib.Tactic

namespace SingletonPrefixCharge

/-- Empty and occupied leaves are represented explicitly, with arbitrary acceptance. -/
inductive Tree where
  | leaf (accept : Bool)
  | node (l r : Tree)

namespace Tree

def count : Tree → ℕ
  | .leaf b => b.toNat
  | .node l r => count l + count r

noncomputable def reciprocal (n : ℕ) : ℝ := (n : ℝ)⁻¹

def single (n : ℕ) : ℝ := if n = 1 then 1 else 0

/-- Unnormalized sum along a fair path. The last visit gets double weight. -/
noncomputable def charge (f : ℕ → ℝ) : Tree → ℝ
  | .leaf b => 2 * f b.toNat
  | .node l r => f (count l + count r) + (charge f l + charge f r)/2

lemma empty (l : Tree) (h : l.count = 0) (f : ℕ → ℝ) (hz : f 0 = 0) :
    charge f l = 0 := by
  induction l with
  | leaf b => simp [count] at h; simp [charge, h, hz]
  | node l r hl hr =>
    simp only [count, Nat.add_eq_zero_iff] at h
    rw [charge, hl h.1, hr h.2, h.1, h.2]
    simp [hz]

/-- At depth d the total weight for this charge is d+2. -/
theorem singleton (l : Tree) : charge single l ≤ 2 := by
  induction l with
  | leaf b => cases b <;> norm_num [charge,single]
  | node l r hl hr =>
    rw [charge]
    by_cases h : l.count + r.count = 1
    · have hor : l.count = 0 ∨ r.count = 0 := by omega
      rw [single, if_pos h]
      rcases hor with e | e
      · rw [empty l e single (by simp [single])]; linarith
      · rw [empty r e single (by simp [single])]; linarith
    · rw [single, if_neg h]; linarith

lemma harmonic (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    4 * reciprocal (a+b) ≤ reciprocal a + reciprocal b := by
  unfold reciprocal
  push_cast
  have h : 0 < (a:ℝ) := by exact_mod_cast ha
  have i : 0 < (b:ℝ) := by exact_mod_cast hb
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg ((a:ℝ) - b)]

lemma unit (n : ℕ) : reciprocal n ≤ 1 := by
  unfold reciprocal
  by_cases h : n = 0
  · simp [h]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

/-- Doubling the first visit too gives total weight d+3. -/
theorem forced (l : Tree) : reciprocal l.count + charge reciprocal l ≤ 3 := by
  induction l with
  | leaf b => cases b <;> norm_num [charge,reciprocal,count]
  | node l r hl hr =>
    rw [charge, count]
    by_cases a : l.count = 0
    · rw [empty l a reciprocal (by simp [reciprocal]), a, zero_add]
      linarith [unit r.count]
    by_cases b : r.count = 0
    · rw [empty r b reciprocal (by simp [reciprocal]), b, add_zero]
      linarith [unit l.count]
    linarith [harmonic l.count r.count (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)]

end Tree

open Finset
theorem hybrid (d : ℕ) (f : ℕ → ℝ) (g : ℝ)
    (h : g * d < f d - f 0) : ∃ i < d, g < f (i+1) - f i := by
  by_contra! bad
  have le : ∑ i ∈ range d, (f (i+1) - f i) ≤ ∑ _i ∈ range d, g :=
    sum_le_sum fun i hi => bad i (mem_range.mp hi)
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul, mul_comm] at le
  exact (not_lt_of_ge le) h

end SingletonPrefixCharge
