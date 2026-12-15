import Mathlib.Tactic

/- Simultaneous deaths on one step of the hash process.
The unnormalized harmonic saving is drop m k, including the one-by-one fee k/m. -/
namespace ExcessHarmonicDeletion
open Finset

noncomputable def drop (m k : ℕ) : ℝ := ∑ i ∈ range k, 1 / ((m:ℝ) - i)
noncomputable def pairs (k : ℕ) : ℝ := ∑ i ∈ range k, (i:ℝ)

theorem count (k : ℕ) : 2 * pairs k = (k:ℝ) * (k - 1:ℝ) := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [pairs, sum_range_succ, Nat.cast_succ] at *
    linarith

theorem overrun (m k : ℕ) (h : k ≤ m) :
    (drop m k - k / (m:ℝ)) * ((m:ℝ) * (m - 1:ℝ)) ≤
      (drop m m - 1) * ((k:ℝ) * (k - 1:ℝ)) := by
  by_cases hz : m = 0
  · have : k = 0 := by omega
    simp [hz, this]
  have hm : 0 < (m:ℝ) := by positivity
  have aux (l : ℕ) (hl : l ≤ m) :
      drop m l - l / (m:ℝ) = ∑ i ∈ range l, (i:ℝ) / ((m:ℝ) * (m-i:ℝ)) := by
    rw [drop, ← show (∑ _i ∈ range l, 1 / (m:ℝ)) = (l:ℝ)/m by simp [div_eq_mul_inv],
        ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : (i:ℝ) < m := by exact_mod_cast (mem_range.mp hi).trans_le hl
    have hp := sub_pos.mpr hi'
    field_simp
    ring_nf
    simp
  have step (l : ℕ) (lo : k ≤ l) (hi : l < m) :
      drop m k - k / (m:ℝ) ≤ pairs k * (1 / ((m:ℝ) * (m-l:ℝ))) := by
    rw [aux k h, pairs, sum_mul]
    apply sum_le_sum
    intro i hki
    have il : (i:ℝ) < l := by exact_mod_cast (mem_range.mp hki).trans_le lo
    have lm : (l:ℝ) < m := by exact_mod_cast hi
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hm (sub_pos.mpr lm))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left il.le _) hm.le)
  have avg (l : ℕ) (lo : k ≤ l) (hi : l ≤ m) :
      (drop m k - k / (m:ℝ)) * pairs l ≤ (drop m l - l / (m:ℝ)) * pairs k := by
    induction lo with
    | refl => exact le_rfl
    | @step l hkl ih =>
      have lm : l < m := hi
      have pr : pairs (l+1) = pairs l + l := by simp [pairs, sum_range_succ]
      have de : drop m (l+1) - ((l+1:ℕ):ℝ) / (m:ℝ) =
          drop m l - l / (m:ℝ) + l / ((m:ℝ) * (m-l:ℝ)) := by
        rw [aux (l+1) hi, aux l lm.le, sum_range_succ]
      rw [pr, de, mul_add, add_mul]
      apply add_le_add (ih lm.le)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right (step l hkl lm) (Nat.cast_nonneg (α := ℝ) l)
  have final := avg m h le_rfl
  rw [div_self hm.ne'] at final
  rw [← count, ← count]
  nlinarith only [final]

#print axioms count
#print axioms overrun
end ExcessHarmonicDeletion
