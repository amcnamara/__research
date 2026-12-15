import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Signed paths on the tilted cube, grouped by their final label.  The path
weight with the larger overlap parameter is positive and unrestricted.
When comparing two domains that contain the same ball around the center,
their membership indicators agree on every path too short to leave it.
-/
namespace LongTiltedPaths
open Finset

variable {I J : Type*}

/-- The squared error of all endpoint sums is bounded by the enlarged
kernel's squared column norm times a single path-length penalty. -/
theorem omitted (Y : Finset I) (paths : I → Finset J)
    (w b : I → J → ℝ) (d : I → J → ℕ)
    (left right : I → J → Prop) [∀ i j, Decidable (left i j)] [∀ i j, Decidable (right i j)]
    (L : ℕ) (r : ℝ) (hr : 0 ≤ r) (small : r ≤ 1)
    (hb : ∀ i ∈ Y, ∀ j ∈ paths i, 0 ≤ b i j)
    (hw : ∀ i ∈ Y, ∀ j ∈ paths i, |w i j| ≤ r ^ d i j * b i j)
    (same : ∀ i ∈ Y, ∀ j ∈ paths i, d i j ≤ L → (left i j ↔ right i j)) :
    ∑ i ∈ Y, ((∑ j ∈ paths i, if left i j then w i j else 0) -
      (∑ j ∈ paths i, if right i j then w i j else 0))^2 ≤
      (r ^ (L+1))^2 * ∑ i ∈ Y, (∑ j ∈ paths i, b i j)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_sub_distrib, ← mul_pow, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have pos := mul_nonneg (pow_nonneg hr (L+1)) (hb i hi j hj)
  by_cases h : d i j ≤ L
  · simp only [same i hi j hj h, sub_self, abs_zero]
    exact pos
  · have h1 : |w i j| ≤ r ^ (L+1) * b i j :=
      (hw i hi j hj).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr small (Nat.lt_of_not_ge h)) (hb i hi j hj))
    by_cases a : left i j <;> by_cases c : right i j <;>
      simp only [a, c, ↓reduceIte, sub_self, abs_zero, zero_sub, abs_neg, sub_zero] <;>
      assumption

end LongTiltedPaths

#print axioms LongTiltedPaths.omitted
