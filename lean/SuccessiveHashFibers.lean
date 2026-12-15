import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SuccessiveHashFibers

/-- Weights include the probability of selecting this binary value alone.
    Each value gets the same inner bound even with unequal fibre sizes. -/
theorem select {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (q v : ℝ)
    (hq : 1 ≤ q) (hv : 3/4 ≤ v)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (outer : 3/16/q ≤ ∑ i ∈ s, w i)
    (inner : ∀ i ∈ s, 2/27/q ≤ p i) :
    1/96/q/q ≤ v * ∑ i ∈ s, w i * p i := by
  have q0 : 0 ≤ q := by linarith
  have a : 0 ≤ 2/27/q := div_nonneg (by norm_num) q0
  have b : 0 ≤ v := by linarith
  have step : (3/16/q)*(2/27/q) ≤ ∑ i ∈ s, w i*p i := by
    refine le_trans (mul_le_mul_of_nonneg_right outer a) ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (inner i hi) (hw i hi)
  have c : 0 ≤ 3/16/q := div_nonneg (by norm_num) q0
  have r := mul_le_mul hv step (mul_nonneg c a) b
  simp only [div_eq_mul_inv] at r ⊢
  linarith

/-- In both cases t is the reciprocal occupancy, k the number of
    live children and u the sum of their reciprocal occupancies. -/
theorem binary (t k u : ℝ) (kt : k*t ≤ 1)
    (hk : k = 1 ∨ k = 2) (cs : k*k*t ≤ u) :
    t + (3*k-u)/2 ≤ 3-t := by
  rcases hk with h | h <;> subst k <;> linarith

theorem ternary (t k u : ℝ) (kt : k*t ≤ 1)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (cs : k*k*t ≤ u) :
    t + (2*k-u/2)/3 ≤ 2-t/2 := by
  rcases hk with h | h | h <;> subst k <;> linarith

#print axioms select
#print axioms binary
#print axioms ternary
end SuccessiveHashFibers
