import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace CountMessagePrice

/-- The same rank is charged at distinct nonnegative offsets. -/
theorem geometric (s : Finset ℕ) (n : ℕ) (hs : s ⊆ range n) :
    ∑ j ∈ s, (3/4 : ℝ)^j ≤ 4 := by
  have h : (0 : ℝ) ≤ 3/4 := by norm_num
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => pow_nonneg h i)).trans
  have e := geom_sum_mul_neg (3/4 : ℝ) n
  linarith [pow_nonneg h n]

/-- For one advice message, sum the high-rank charge over all counts. -/
theorem packing (targets ranks : Finset ℕ) (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hb : ∀ i ∈ ranks, 0 ≤ b i)
    (hc : ∀ i ∈ ranks, ∑ j ∈ targets, c j i ≤ 4) :
    ∑ j ∈ targets, ∑ i ∈ ranks, c j i * b i ≤ 4 * ∑ i ∈ ranks, b i := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc i hi) (hb i hi)

/-- Large forced expenses can contribute only linearly in the tail.
Here u = cube root of the normalized expense, l the cube root of
the cutoff, and c the constant from the informed bound. -/
theorem expensive (u l c : ℝ) (hl : 0 ≤ l) (h : l ≤ u) (hc : 0 ≤ c) :
    l * (c * u^2) ≤ c * u^3 := by
  have b : 0 ≤ u := hl.trans h
  have m := mul_le_mul_of_nonneg_right h (mul_nonneg hc (sq_nonneg u))
  linarith

/-- Wrong-width exposure. Multiplying two independent trigger
probabilities suffices to bound the expense at the shorter cap. -/
theorem trigger (a b t l r d : ℝ)
    (ha : a^2*l ≤ t) (hb : b^2*r ≤ t)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hd : d^2*l ≤ r) :
    (d*a*b*l)^2 ≤ t^2 := by
  calc
    _ = (d^2*l) * (a^2*l*b^2) := by ring
    _ ≤ r * (a^2*l*b^2) := mul_le_mul_of_nonneg_right hd
      (mul_nonneg (mul_nonneg (sq_nonneg a) hl) (sq_nonneg b))
    _ = (a^2*l)*(b^2*r) := by ring
    _ ≤ t*t := mul_le_mul ha hb (mul_nonneg (sq_nonneg b) hr) ht
    _ = t^2 := by ring

#print axioms geometric
#print axioms packing
#print axioms expensive
#print axioms trigger
end CountMessagePrice
