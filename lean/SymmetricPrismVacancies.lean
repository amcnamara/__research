import Mathlib.Tactic

namespace SymmetricPrismVacancies

variable {I J : Type} [Fintype I] [Fintype J]

/-- Combine all ratios against one fixed positive term by taking one reciprocal. -/
theorem row (x : ℝ) (y l u : J → ℝ) (k : ℝ)
    (pl : 0 < ∑ j, l j)
    (h : ∀ j, l j ≤ y j / x ∧ y j / x ≤ u j ∧ u j ≤ k * l j) :
    1 / (∑ j, u j) ≤ x / (∑ j, y j) ∧
    x / (∑ j, y j) ≤ 1 / (∑ j, l j) ∧
    1 / (∑ j, l j) ≤ k * (1 / (∑ j, u j)) := by
  have a : (∑ j, l j) ≤ (∑ j, y j) / x := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => (h j).1
  have b : (∑ j, y j) / x ≤ ∑ j, u j := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => (h j).2.1
  have c : (∑ j, u j) ≤ k * ∑ j, l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h j).2.2
  have p := pl.trans_le a
  have q := p.trans_le b
  rw [← one_div_div (∑ j, y j) x]
  refine ⟨one_div_le_one_div_of_le p b, one_div_le_one_div_of_le pl a, ?_⟩
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ pl q, one_mul]
  exact c

/-- The same single factor k survives any number of terms on both sides. -/
theorem sectors (x : I → ℝ) (y : J → ℝ) (l u : I → J → ℝ) (k : ℝ)
    (pl : ∀ i, 0 < ∑ j, l i j)
    (h : ∀ i j, l i j ≤ y j / x i ∧ y j / x i ≤ u i j ∧ u i j ≤ k * l i j) :
    (∑ i, 1 / (∑ j, u i j)) ≤ (∑ i, x i) / (∑ j, y j) ∧
    (∑ i, x i) / (∑ j, y j) ≤ (∑ i, 1 / (∑ j, l i j)) ∧
    (∑ i, 1 / (∑ j, l i j)) ≤ k * (∑ i, 1 / (∑ j, u i j)) := by
  have r := fun i => row (x i) y (l i) (u i) k (pl i) (h i)
  rw [Finset.sum_div, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (r i).1),
         Finset.sum_le_sum (fun i _ => (r i).2.1),
         Finset.sum_le_sum (fun i _ => (r i).2.2)⟩

theorem diameter (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 1 ≤ r)
    (bound : y ≤ r^2*x) :
    y/(1+y) - x/(1+x) ≤ (r-1)/(r+1) := by
  have pr : 0 < r := by linarith
  have a : y/(1+y) ≤ r^2*x/(1+r^2*x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [bound]
  refine (sub_le_sub_right a _).trans ?_
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (1-r*x))]

theorem budget :
    let r : ℝ := (14483/8390)^2
    (r-1)/(r+1)/2 + 2/4096 < 1/4 := by
  norm_num

#print axioms row
#print axioms sectors
#print axioms diameter
#print axioms budget
end SymmetricPrismVacancies
