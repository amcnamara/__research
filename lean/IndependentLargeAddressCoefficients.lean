import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneRoutedAnswer
open Finset

/-- Conditional on every other pair, an agreeing and a disagreeing
sign contribute (±2,0) or (0,±2). Replacing them by independent pairs
in the two sums only raises this mixed moment for convex tests. -/
theorem replace (u v x y a b : ℝ) (conv₁ : 2*x ≤ u+v) (conv₂ : 2*y ≤ a+b) :
    (u*y + v*y + x*a + x*b)/4 ≤
      ((u + v + 2*x)/4) * ((a + b + 2*y)/4) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr conv₁) (sub_nonneg.mpr conv₂)]

theorem clip (z : ℝ) (h : 2 ≤ z) : z ≤ 2*(z-1)^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 2*z-1 by linarith only [h])]

/-- On equal and opposite linear parts use the second moment.
Every other pair is priced by independent copies. -/
theorem square (I : Type*) [Fintype I] (F : I → I → ℝ)
    (exception : I → Finset I) (cnt : ∀ i, (exception i).card ≤ 2)
    (cap : ℝ) (hc : 0 ≤ cap)
    (hi : ∀ i j, F i j ≤ cap)
    (lo : ∀ i j, j ∉ exception i → F i j ≤ 1) :
    ∑ i, ∑ j, (F i j - 1) ≤ Fintype.card I * (2 * cap) := by
  classical
  have row (i : I) : ∑ j, (F i j - 1) ≤ 2 * cap := by
    let v := fun j => if j ∈ exception i then cap else (0 : ℝ)
    have h : ∀ j, F i j - 1 ≤ v j := by
      intro j
      unfold v
      split
      · linarith only [hi i j]
      · next h => linarith only [lo i j h]
    refine (sum_le_sum (s := univ) fun j _ => h j).trans ?_
    unfold v
    rw [← sum_filter]
    have same : univ.filter (fun j => j ∈ exception i) = exception i := by
      ext
      simp
    rw [same, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt i) hc
  simpa using (sum_le_sum (s:=univ) fun i _ => row i)

/-- Outside a proposed set of frequencies, flattening an address law
loses at most the sum of the squared coefficients there in squared norm. -/
theorem tails (I : Type*) [Fintype I] (s : Finset I)
    (v : I → ℝ) (d : ℝ) (h : ∀ i ∈ s, |v i| ≤ d) :
    ∑ i ∈ s, (v i)^2 ≤ (Fintype.card I : ℝ) * d^2 := by
  have point (i) (hi : i ∈ s) : (v i)^2 ≤ d^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) _
  refine (sum_le_sum point).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) (sq_nonneg _)

#print axioms replace
#print axioms clip
#print axioms square
#print axioms tails
end OneRoutedAnswer
