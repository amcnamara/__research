import Mathlib

namespace FirstSuccessAmongIntersections

open Finset

variable {I X : Type} [Fintype I] [Fintype X]

def kernel (H : I → X → ℝ) (w : I → ℝ) (x : X) :=
  ∑ i, w i * H i x

/-- Inputs are orthogonal rows with given reciprocal square norms. -/
theorem kernelMass [DecidableEq I] (H : I → X → ℝ) (w : I → ℝ)
    (orth : ∀ i j, (∑ x, (w i * H i x) * (w j * H j x)) =
      if j = i then w i else 0) :
    (∑ x, kernel H w x ^ 2) = ∑ i, w i := by
  simp only [kernel, sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [orth]

theorem kernelLaw [DecidableEq I] (H : I → X → ℝ) (w : I → ℝ)
    (orth : ∀ i j, (∑ x, (w i * H i x) * (w j * H j x)) =
      if j = i then w i else 0)
    (x₀ : X) (zero : ∀ i, H i x₀ = 1) (pos : 0 < ∑ i, w i) :
    let p := fun x => kernel H w x ^ 2 / ∑ i, w i
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ p x₀ = ∑ i, w i := by
  dsimp only
  refine ⟨fun x => div_nonneg (sq_nonneg _) pos.le, ?_, ?_⟩
  · rw [← sum_div, kernelMass H w orth, div_self pos.ne']
  · have h : kernel H w x₀ = ∑ i, w i := by simp [kernel, zero]
    rw [h, sq, mul_div_cancel_right₀ _ pos.ne']

/-- Loss of mass from the true first success in one more kernel step. -/
theorem tailStep (m j : ℝ) (lo : 0 ≤ j) (hj : j ≤ m) :
    (m-j)/(m+j+1) ≤ Real.exp (-((2*j+1)/(2*m+1))) := by
  have hm : 0 ≤ m := by linarith
  have v : (2*j+1)/(2*m+1) ≤ (2*j+1)/(m+j+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc
    _ = -((2*j+1)/(m+j+1)) + 1 := by field_simp; ring
    _ ≤ -((2*j+1)/(2*m+1)) + 1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

/-- Errors add along the chosen path. No factor charging every unchosen
    side is needed, even when their subsequent queries are different. -/
theorem nodeStep [DecidableEq I] (p f : I → ℝ) (h : ∀ i, 0 ≤ p i)
    (sumP : ∑ i, p i = 1) (small : ∀ i, |f i| ≤ 1)
    (j : I) (a e δ : ℝ) (ha : |a| ≤ 1) (prior : |f j - a| ≤ e)
    (first : 1 - δ ≤ p j) : |(∑ i, p i * f i) - a| ≤ e + 2*δ := by
  have bounds (i) : |f i - a| ≤ (if i = j then e else 0) +
                                         (if i = j then 0 else 2) := by
    by_cases h' : i = j
    · simpa [h'] using prior
    simp only [if_neg h', zero_add]
    exact (abs_sub _ _).trans (by linarith [small i])
  have hj : p j ≤ 1 := by
    rw [← sumP]
    exact single_le_sum (f := p) (fun i _ => h i) (mem_univ j)
  have je := mul_le_mul_of_nonneg_right hj ((abs_nonneg _).trans prior)
  calc
    _ = |∑ i, p i * (f i - a)| := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sumP, one_mul]
    _ ≤ ∑ i, |p i * (f i - a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((if i = j then p i * e else 0) +
                      (2 * p i - (if i = j then 2 * p i else 0))) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (h i)]
        apply (mul_le_mul_of_nonneg_left (bounds i) (h i)).trans
        by_cases hi : i = j <;> simp [hi]
        linarith
    _ ≤ _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sumP]
        simp
        linarith

/-- The second difference of a product of affine bits tests the
    determinant of the two sampled coordinate projections. -/
theorem mixed (a b x y u v : ZMod 2) :
    a*b + (a+x)*(b+y) + (a+u)*(b+v) + (a+x+u)*(b+y+v) =
      x*v + u*y := by decide +revert

#print axioms kernelLaw
#print axioms tailStep
#print axioms nodeStep
#print axioms mixed

end FirstSuccessAmongIntersections
