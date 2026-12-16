import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A known trigger value and an unknown nonzero change. Use weights on
individual deviations rather than a uniform alphabet with a single hit. -/
namespace OneCorrectedBlock
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

theorem mass (y : ℝ) :
    (∑ u : α → Bool, ∏ i, if u i then y else 1) =
    (1+y)^Fintype.card α := by
  rw [← Fintype.prod_sum (fun _ : α => fun b : Bool => if b then y else 1)]
  simp [Fintype.sum_bool, add_comm]

theorem bound (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (h : (1+y)^Fintype.card α ≤ 2) (f : (α → Bool) → Bool)
    (hf : f (fun _ => false) = false) (a : β → Bool) :
    0 ≤ ∑ u : α → Bool, ∑ v : β → Bool,
      ((if f u then (-1 : ℝ) else 1) * ∏ i, (if u i then y else 1)) *
        ∏ i, (if v i then (if a i then -y else y) else 1) := by
  let w (u : α → Bool) : ℝ := ∏ i, if u i then y else 1
  let z : α → Bool := fun _ => false
  have localBound (u : α → Bool) :
      (if u = z then 2 else 0 : ℝ) - w u ≤
        (if f u then (-1 : ℝ) else 1) * w u := by
    by_cases hu : u = z
    · subst u
      simp [w,z,hf]
      all_goals linarith
    · have pos : 0 ≤ w u := prod_nonneg fun i _ => by split <;> linarith
      rw [if_neg hu]
      cases f u <;> simp
      linarith
  have touched := sum_le_sum (s := univ) fun u _ => localBound u
  rw [sum_sub_distrib] at touched
  have H : 0 ≤ ∑ u, (if f u then (-1 : ℝ) else 1) * w u := by
    apply le_trans _ touched
    simp only [sum_ite_eq', mem_univ, if_true, w, mass]
    exact sub_nonneg.mpr h
  have outside : 0 ≤ ∑ v : β → Bool, ∏ i,
      (if v i then (if a i then -y else y) else 1) := by
    rw [← Fintype.prod_sum (fun i : β => fun b : Bool => if b then
      (if a i then -y else y) else 1)]
    apply prod_nonneg
    intro i _
    cases e : a i <;> simp [Fintype.sum_bool,e] <;> linarith
  simp only [← mul_sum, ← sum_mul]
  exact mul_nonneg H outside

theorem preceding (i : ℕ) :
    (∑ j ∈ range i, (2:ℤ)^j) + 1 = 2^i := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith

theorem gain (i r : ℕ) (hi : i < r) :
    (∑ j ∈ range r, (if j = i then (2:ℤ)^j else if j < i then -(2:ℤ)^j else 0)) = 1 := by
  let value (j : ℕ) : ℤ := if j = i then 2^j else if j < i then -(2:ℤ)^j else 0
  have earlier : (∑ j ∈ range i, value j) = - ∑ j ∈ range i, (2:ℤ)^j := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    simp [value,h,h.ne]
  change ∑ j ∈ range r, value j = 1
  rw [← sum_subset (range_mono hi) (f := value) (by
    intro j hj h
    have g : i < j := by simp only [mem_range] at h; omega
    simp [value,g.ne',not_lt.mpr g.le]),sum_range_succ,earlier]
  simp only [value, if_true]
  linarith [preceding i]

#print axioms mass
#print axioms bound
#print axioms gain
end OneCorrectedBlock
