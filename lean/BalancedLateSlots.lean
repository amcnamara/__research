import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace BalancedLateSlots
open Finset

variable {ι : Type*} [Fintype ι]

/-- Use square roots of the conditional weights. The signed response
need not have the same sign at every ordering of the matching. -/
theorem ordered (x u v : ι → ℝ) (cost : ℝ)
    (nn : 0 ≤ cost)
    (c : ℝ) (cross : (∑ i, u i ^ 2) * (∑ i, v i ^ 2) ≤ c^2) (hc : 0 ≤ c)
    (price : ι → ℝ)
    (given : ∀ i, x i ^ 2 ≤ price i + cost * (u i * v i)) :
    (∑ i, x i)^2 ≤ (Fintype.card ι : ℝ) * ((∑ i, price i) + cost * c) := by
  have hx : (∑ i, x i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) x
  have huv := (sum_mul_sq_le_sq_mul_sq univ u v).trans cross
  have h : ∑ i, u i * v i ≤ c := by nlinarith
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (sum_le_sum (s := univ) (fun i _ => given i)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h nn)

omit [Fintype ι] in
/-- Remove orderings which exceed the relative budget by charging
the sum of squared answers on just those orderings. -/
theorem trim (x g : ι → ℝ) (bad : Finset ι)
    (t a : ℝ) (ht : 0 < t)
    (exceeds : ∀ i ∈ bad, t * x i ^ 2 ≤ g i)
    (total : (bad.card : ℝ) * ∑ i ∈ bad, g i ≤ t*a^2) (ha : 0 ≤ a) :
    ∑ i ∈ bad, x i ≤ a := by
  have hx : (∑ i ∈ bad, x i)^2 ≤ (bad.card : ℝ) * ∑ i ∈ bad, x i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq bad (fun _ : ι => (1 : ℝ)) x
  have h := sum_le_sum exceeds
  rw [← mul_sum] at h
  have h' := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg bad.card)).trans total
  rw [mul_left_comm] at h'
  have hs := hx.trans (le_of_mul_le_mul_left h' ht)
  nlinarith

#print axioms ordered
#print axioms trim
end BalancedLateSlots
