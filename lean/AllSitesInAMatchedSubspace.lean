import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
namespace AllSitesInAMatchedSubspace

/-- Sum every singleton test on a support. Each event asks for one survivor,
but no position has to be chosen in advance. -/
theorem allMarks {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (A : ι → ℝ) {v : ℝ} (hv : 0 < v) :
    (∑ J ∈ S.powerset, ∑ j ∈ S,
        if J = {j} then (1-v)^J.card * v^(S.card-J.card) *
          (A j / v^(S.card-1)) else 0) = (1-v) * ∑ j ∈ S, A j := by
  classical
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq' S.powerset, if_pos (mem_powerset.mpr (singleton_subset_iff.mpr hj))]
  rw [card_singleton, pow_one, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hv.ne')]

/-- C S bounds the word cost and unmatched mass together.
Only C pays the cut-off k, not the first-step coefficient loss u. -/
theorem layer {ι : Type*} (F : Finset (Finset ι)) (C mass : Finset ι → ℝ)
    (A : Finset ι → ι → ℝ) {g u w tail B t : ℝ} {k : ℕ}
    (hg : 0 ≤ g)
    (small : ∀ S ∈ F, S.card ≤ k)
    (pos : ∀ S ∈ F, 0 ≤ C S)
    (cover : ∀ S ∈ F, g * mass S ≤ ∑ j ∈ S, (2*C S + 2*A S j))
    (cost : ∑ S ∈ F, C S ≤ t)
    (pay : ∑ S ∈ F, ∑ j ∈ S, A S j ≤ B)
    (split : w ≤ u + tail + ∑ S ∈ F, mass S) :
    g * w ≤ g * (u + tail) + 2*k*t + 2*B := by
  have h : g * (∑ S ∈ F, mass S) ≤
      2*k*(∑ S ∈ F, C S) + 2*(∑ S ∈ F, ∑ j ∈ S, A S j) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S hs => le_trans (cover S hs) ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have q : (S.card : ℝ) ≤ k := Nat.cast_le.mpr (small S hs)
    linarith only [mul_le_mul_of_nonneg_right q (pos S hs)]
  have f := mul_le_mul_of_nonneg_left split hg
  have x := mul_le_mul_of_nonneg_left cost (show (0:ℝ) ≤ 2*k from
    mul_nonneg (by norm_num) (Nat.cast_nonneg k))
  linarith only [h, f, x, pay]

#print axioms allMarks
#print axioms layer
end AllSitesInAMatchedSubspace
