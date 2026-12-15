import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the same absolute correlation array by either orientation of the
transcript. All quantities below are real. The correlation has already been
averaged over both independent raw inputs before taking absolute values. -/
namespace WeightedWireOrientations
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem average {x y f r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : f^2 ≤ r^2*x*y) : 2*f ≤ r*(x+y) := by
  have w : (2*f)^2 ≤ (r*(x+y))^2 := by
    nlinarith only [h, sq_nonneg (r*(x-y))]
  nlinarith only [w, mul_nonneg hr (add_nonneg hx hy)]

/-- Obtain a row sum bound from the two ordered traversal norms. -/
theorem row (x y f : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, (f i)^2 ≤ r^2*x i*y i)
    (sx : ∑ i, x i ≤ 1) (sy : ∑ i, y i ≤ 1) :
    ∑ i, f i ≤ r := by
  have w := sum_le_sum (s := univ) (fun i _ => average (hx i) (hy i) hr (h i))
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at w
  nlinarith only [w, mul_le_mul_of_nonneg_left sx hr,
    mul_le_mul_of_nonneg_left sy hr]

theorem weighted (u : ι → ℝ) (v : κ → ℝ) (c f : ι → κ → ℝ) {r B : ℝ}
    (hb : 0 ≤ B) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∑ i, u i = 1) (sv : ∑ j, v j = 1)
    (hf : ∀ i j, 0 ≤ f i j)
    (hc : ∀ i j, (c i j)^2 ≤ B^2 * u i * v j)
    (rows : ∀ i, ∑ j, f i j ≤ r)
    (cols : ∀ j, ∑ i, f i j ≤ r) :
    ∑ i, ∑ j, c i j * f i j ≤ B*r := by
  have hr : ∑ i, ∑ j, u i * f i j ≤ r := by
    simp_rw [← mul_sum]
    have p := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (rows i) (hu i)
    rwa [← sum_mul, su, one_mul] at p
  have ht : ∑ i, ∑ j, v j * f i j ≤ r := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    have p := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (cols j) (hv j)
    rwa [← sum_mul, sv, one_mul] at p
  have h : 2*(∑ i, ∑ j, c i j * f i j) ≤
      B*((∑ i, ∑ j, u i * f i j)+(∑ i, ∑ j, v j * f i j)) := by
    simp_rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← add_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (average (hu i) (hv j) hb (hc i j)) (hf i j)
  linarith only [h, mul_le_mul_of_nonneg_left hr hb,
    mul_le_mul_of_nonneg_left ht hb]

end WeightedWireOrientations
#print axioms WeightedWireOrientations.average
#print axioms WeightedWireOrientations.row
#print axioms WeightedWireOrientations.weighted
