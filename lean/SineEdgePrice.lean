import Mathlib.Tactic

namespace SineEdgePrice
open Finset

/-- Half the unmatched mass is lost when the two groups are the only useful
    edges. A strictly cheaper internal edge can refund only a fixed fraction. -/
theorem loss (x y r b : ℝ) (bound : 2*b ≤ r*(x^2+y^2)) :
    (1-r)*(x^2+y^2)/2 ≤ (x^2+y^2)/2-b := by
  nlinarith only [bound]

/-- A comparison of tangent probes yields the coefficient even if some
    directed capacity was lost. -/
theorem tangent (d k y c : ℝ) (hd : 0 < d) (hk : 0 < k) (hy : 0 ≤ y)
    (probe : d*(y^2+k^2) ≤ 2*c*y) :
    d*k ≤ c := by
  have hy' : 0 < y := lt_of_le_of_ne hy (by
    intro h
    rw [← h] at probe
    have hn : 0 < d*k^2 := by positivity
    nlinarith only [probe,hn])
  apply le_of_mul_le_mul_right _ hy'
  nlinarith only [probe,mul_nonneg hd.le (sq_nonneg (y-k))]

/-- Counterpart to the normalized row sum, with a possible zero count. -/
theorem budget {ι : Type*} [Fintype ι] (p cost : ι → ι → ℝ) (a : ℝ)
    (row : ∀ i, ∑ j, p i j=1)
    (price : ∀ i j, cost i j ≤ a*((p i j+p j i)/2)) :
    ∑ i, ∑ j, cost i j ≤ Fintype.card ι * a := by
  have h : ∑ i, ∑ j, p j i = (Fintype.card ι : ℝ) := by
    rw [sum_comm]
    simp [row]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => price i j).trans
  simp_rw [← mul_sum, ← sum_div, sum_add_distrib]
  rw [h]
  simp [row]
  nlinarith

/-- Encode the cost of a coherent translation with two sampling errors. -/
theorem erase (v x r : ℝ)
    (h : 2-2*v ≤ (x+2*r)^2) :
    1-v ≤ x^2/2+2*x*r+2*r^2 := by
  nlinarith only [h]

/-- Strict slack on each of the two peripheral groups of the 32-name test. -/
theorem orthogonal : (32:ℝ)/81 < (56:ℝ)/81 ∧
    (14:ℝ) - 18*(7/9) = 0 ∧ (14:ℝ)^2*(8/7)=18^2*(56/81) := by
  norm_num

end SineEdgePrice
