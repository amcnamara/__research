import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TaggedExchangeIntervals
open Finset

/-- The potential is invariant under a change in the chosen
predominant direction. The information costs are in bits. -/
theorem budget {r : ℕ} (hr : 0 < r) (s E : ℝ) (hs : 0 ≤ s)
    (cost reverse : Fin r → ℝ) (positive : ∀ i, 0 ≤ reverse i) (D : ℕ → ℝ)
    (start : D 0 = 5) (finish : D r ≤ 755*s)
    (fees : ∑ i, cost i ≤ 2+E)
    (step : ∀ i, D i.val - D (i.val+1) ≤
      2*cost i + 2845*s + 132*Real.sqrt (reverse i)) :
    1/2 ≤ E + 1800*(r:ℝ)*s + 66*Real.sqrt ((r:ℝ)*∑ i, reverse i) := by
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [Fin.sum_univ_eq_sum_range (fun j => D j - D (j+1)),
    sum_range_sub', start, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have cs : ∑ i, Real.sqrt (reverse i) ≤ Real.sqrt ((r:ℝ)*∑ i, reverse i) := by
    have a := Real.sum_sqrt_mul_sqrt_le univ (f := fun i : Fin r => 1)
      (g := reverse) (fun _ => zero_le_one) positive
    simpa [Real.sqrt_mul (Nat.cast_nonneg r)] using a
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right rp hs]

theorem gap {r s E : ℝ} (hr : 1 ≤ r) (fee : E = s^2)
    (oneWay : 1/2 ≤ E + 1800*r*s) :
    1 ≤ (7200*r)^2*E := by
  by_cases h : 1 ≤ 7200*r*s
  · rw [fee, ← mul_pow]
    nlinarith
  · have a : 1/4 ≤ E := by linarith
    have b : 4 ≤ (7200*r)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

end TaggedExchangeIntervals
#print axioms TaggedExchangeIntervals.budget
#print axioms TaggedExchangeIntervals.gap
