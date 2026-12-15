import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace AggregateForcedBias

/-- a is the signed score restricted to forced masks, p their fraction,
and b the clean Fourier probability of a verifiable candidate. -/
theorem tangent (a p b c : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (slice : a^2 ≤ p*b) : 2*c*a - c^2*p ≤ b := by
  rcases hp.eq_or_lt with h|h
  · subst p
    have ha : a = 0 := by nlinarith
    simp [ha, hb]
  by_contra! bad
  nlinarith only [slice, mul_lt_mul_of_pos_left bad h, sq_nonneg (a-c*p)]

/-- Average over all seeds; signs across different buckets can disagree.
Take c equal to the conditional correlation retained after truncation. -/
theorem average {ι : Type} (I : Finset ι) (a p b w : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hb : ∀ i ∈ I, 0 ≤ b i)
    (slice : ∀ i ∈ I, a i ^ 2 ≤ p i * b i)
    (score : c * (∑ i ∈ I, w i * p i) ≤ ∑ i ∈ I, w i * a i) :
    c^2 * (∑ i ∈ I, w i * p i) ≤ ∑ i ∈ I, w i * b i := by
  have aux : (∑ i ∈ I, (2*c*(w i*a i) - c^2*(w i*p i))) ≤
      ∑ i ∈ I, w i*b i := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have v := tangent (a i) (p i) (b i) c (hp i hi) (hb i hi) (slice i hi)
    linarith only [mul_le_mul_of_nonneg_left v (hw i hi)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at aux
  linarith only [aux, mul_le_mul_of_nonneg_left score hc]

theorem singleton (m pp : ℝ) (lo : 1/4 ≤ m) (hi : m ≤ 1/2)
    (second : m-m^2 ≤ pp) : 3/16 ≤ pp := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

#print axioms tangent
#print axioms average
#print axioms singleton
end AggregateForcedBias
