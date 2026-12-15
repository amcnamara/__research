import Mathlib.Tactic

/-! The two square costs when testing a subset chosen after a finite list of maps. -/
namespace ExposedFibreSquares
open Finset

/-- The functions are centered fibre means. Their mixed moments vanish for
distinct maps. The weight need not sum to one. -/
theorem bessel {ι Ω : Type*} (I : Finset ι) (u : Finset Ω)
    (w f : Ω → ℝ) (g : ι → Ω → ℝ) (hw : ∀ x ∈ u, 0 ≤ w x)
    (hself : ∀ i ∈ I, ∑ x ∈ u, w x * g i x * f x =
      ∑ x ∈ u, w x * g i x * g i x)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∑ x ∈ u, w x * g i x * g j x = 0) :
    ∑ i ∈ I, ∑ x ∈ u, w x * g i x * g i x ≤ ∑ x ∈ u, w x * (f x)^2 := by
  classical
  let s x := ∑ i ∈ I, g i x
  have h (i : ι) (hi : i ∈ I) :
      ∑ x ∈ u, w x * g i x * s x = ∑ x ∈ u, w x * g i x * g i x := by
    simp only [s, mul_sum]
    rw [sum_comm]
    exact sum_eq_single_of_mem i hi (hcross i hi)
  calc
    _ = ∑ i ∈ I, ∑ x ∈ u, (w x * g i x * (2 * f x - s x)) := by
      refine sum_congr rfl fun i hi => ?_
      simp_rw [mul_sub, ← mul_assoc, mul_right_comm (w _ * g i _) 2, mul_comm _ (2:ℝ)]
      rw [sum_sub_distrib, ← mul_sum, hself i hi, h i hi]
      ring
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_mul, ← mul_sum]
      exact sub_nonneg.mp (by
        convert mul_nonneg (hw x hx) (sq_nonneg (f x - s x)) using 1
        dsimp [s]
        ring)

/-- Moving two Bernoulli parameters across their common target preserves
their sum. The cost for a second difference of absolute value at most two
is bounded by the decrease in the squared deviations. -/
theorem balance (a b p d : ℝ) (ha : p ≤ a) (hb : b ≤ p) (hd : |d| ≤ 2) :
    |(p * (a + b - p) - a * b) * d| ≤
      (a-p)^2 + (b-p)^2 - (a+b-2*p)^2 := by
  rw [abs_mul, show p * (a + b - p) - a * b = (a-p)*(p-b) by ring]
  have hz := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  rw [abs_of_nonneg hz]
  exact (mul_le_mul_of_nonneg_left hd hz).trans (le_of_eq (by ring))

#print axioms bessel
#print axioms balance
end ExposedFibreSquares
