import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PairedHistoryWindows
open Finset

/-- Charge boundaries numbered zero to n-1 (cost zero on the
left endpoint). Half-windows have disjoint pairs of boundaries. -/
theorem pair (c : ℕ → ℕ) (n l : ℕ) (fit : l+l ≤ n) (hl : 0 < l) :
    ∃ i < l, l * (c i + c (l+i)) ≤ ∑ j ∈ range n, c j := by
  have h : ∑ i ∈ range l, (c i + c (l+i)) ≤ ∑ j ∈ range n, c j := by
    rw [sum_add_distrib, ← sum_range_add]
    exact sum_le_sum_of_subset_of_nonneg (range_mono fit) (fun _ _ _ => Nat.zero_le _)
  let B := ∑ j ∈ range n, c j
  have h' : ∑ i ∈ range l, l * (c i + c (l+i)) ≤ ∑ _i ∈ range l, B := by
    rw [← mul_sum, sum_const, card_range, smul_eq_mul]
    exact Nat.mul_le_mul_left _ h
  obtain ⟨i, hi, ci⟩ := exists_le_of_sum_le ⟨0, mem_range.mpr hl⟩ h'
  exact ⟨i, mem_range.mp hi, ci⟩

variable {I : Type*} [Fintype I]

/-- The light fourth moment after averaging the uniform right side.
The fourth index is fixed by the first three. Equal first three cost
a, a repeated pair costs b, distinct first three cost d. Index zero
may be retained with its contribution set to zero. -/
theorem light (f : I → I → I → ℝ) (a b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (same : ∀ i, f i i i ≤ a)
    (paired : ∀ i j k, (i ≠ j ∨ j ≠ k) →
          (i = j ∨ i = k ∨ j = k) → f i j k ≤ b)
    (diff : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j k ≤ d) :
    let n : ℝ := Fintype.card I
    ∑ i, ∑ j, ∑ k, f i j k ≤ n*a + 3*n^2*b + n^3*d := by
  classical
  intro n
  have slice (i j : I) :
      ∑ k, f i j k ≤
      (if j = i then a else 0) + (if j = i then n*b else 0) + b + b + n*d := by
    calc
      _ ≤ ∑ k : I, ((if k = i then (if j = i then a else 0) else 0) +
          (if j = i then b else 0) + (if k = i then b else 0) +
          (if k = j then b else 0) + d) := by
        refine sum_le_sum fun k _ => ?_
        by_cases ji : j = i
        · subst j
          by_cases ki : k = i
          · subst k
            simp only [if_true]
            linarith [same i]
          · simp only [if_true, ki, if_false]
            linarith [paired i i k (.inr (Ne.symm ki)) (.inl rfl)]
        by_cases ki : k = i
        · subst k
          simp only [ji, (Ne.symm ji), if_false, if_true]
          linarith [paired i j i (.inl (Ne.symm ji)) (.inr (.inl rfl))]
        by_cases kj : k = j
        · subst k
          simp only [ji, if_true, if_false]
          linarith [paired i j j (.inl (Ne.symm ji)) (.inr (.inr rfl))]
        simp only [ji, ki, kj, if_false]
        linarith [diff i j k (Ne.symm ji) (Ne.symm ki) (Ne.symm kj)]
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
          nsmul_eq_mul, n]
        split <;> simp
  refine (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => slice i j).trans ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul, n]
  exact le_of_eq (by ring)

/-- Averaging over a fair independent sign table recovers the
absolute majority over the withheld completions. -/
theorem localSign (f : I → ℝ) (g : I → ℝ) :
    ∑ i, (f i * g i) * (if (∑ j, f j * g j) < 0 then -1 else 1) =
      |∑ i, f i * g i| := by
  rw [← sum_mul]
  split
  · rename_i h
    rw [abs_of_neg h, mul_neg_one]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h), mul_one]

#print axioms pair
#print axioms light
#print axioms localSign
end PairedHistoryWindows
