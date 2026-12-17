import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnvisitedBinPairsOfTheSignedTable
open Finset

/-- A bin that is infrequently introduced and that never shares
a visibility interval with most of the other bins. -/
theorem light {B : Type*} [Fintype B]
    (r p : ℝ) (enters neighbors : B → ℝ)
    (hr : (Fintype.card B : ℝ) = r)
    (hp : 0 ≤ p) (he : ∀ i, 0 ≤ enters i)
    (hn : ∀ i, 0 ≤ neighbors i)
    (cost : 3*p*(∑ i, enters i) + 3*(∑ i, neighbors i) < r^2) :
    ∃ i, 3*p*enters i < r ∧ 3*neighbors i < r := by
  by_contra h
  have single (i : B) : r ≤ 3*p*enters i + 3*neighbors i := by
    by_cases hit : 3*p*enters i < r
    · have h' : r ≤ 3*neighbors i := le_of_not_gt (fun hh => h ⟨i, hit, hh⟩)
      have h₀ := mul_nonneg hp (he i)
      linarith
    · linarith [hn i]
  have all := sum_le_sum (s := univ) (fun i _ => single i)
  rw [sum_const, card_univ, nsmul_eq_mul, hr, sum_add_distrib, ← mul_sum,
      ← mul_sum] at all
  linarith

/-- Dot products with the full old word still contain the chain of
running product sums. Pull that contribution into the coefficient of
each coordinate before choosing the hidden pattern. -/
theorem prefixSum {I : Type*} [Fintype I] [LinearOrder I]
    {F : Type*} [CommSemiring F] (p x y : I → F) :
    ∑ i, p i * ∑ j, (if j ≤ i then x j*y j else 0) =
      ∑ j, (∑ i, if j ≤ i then p i else 0) * (x j*y j) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  split <;> simp

/-- A common coefficient triple leaves only three parities. -/
theorem payload {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]
    (a b c : F) (x y : I → F) (l r v : F)
    (hl : ∑ i, x i = l) (hr : ∑ i, y i = r) (hv : ∑ i, x i*y i = v) :
    (∑ i, (a*x i + b*y i + c*(x i*y i))) = a*l + b*r + c*v := by
  simp_rw [sum_add_distrib, ← mul_sum, hl, hr, hv]

#print axioms light
#print axioms prefixSum
#print axioms payload
end UnvisitedBinPairsOfTheSignedTable
