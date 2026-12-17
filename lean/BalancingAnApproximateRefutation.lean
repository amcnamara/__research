import Mathlib.Tactic

namespace BalancingAnApproximateRefutation

/-- No closedness of the sum of the cone and the clause space is needed. -/
theorem approximate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (one : E) (conv : Convex ℝ C)
    (zero : 0 ∈ C) (scale : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C)
    (bad : ¬ ∃ f : E →L[ℝ] ℝ, f one = 1 ∧ ∀ x ∈ C, 0 ≤ f x) :
    -one ∈ closure C := by
  by_contra h
  obtain ⟨f, u, lo, hi⟩ :=
    geometric_hahn_banach_point_closed conv.closure isClosed_closure h
  have hu := hi 0 (subset_closure zero)
  rw [map_zero] at hu
  rw [map_neg] at lo
  have ho : 0 < f one := by linarith
  apply bad
  refine ⟨(f one)⁻¹ • f, ?_, ?_⟩
  · simp [ho.ne']
  intro x hx
  apply mul_nonneg (inv_nonneg.mpr ho.le)
  change 0 ≤ f x
  by_contra! ht
  have hp : 0 < u / f x := div_pos_of_neg_of_neg hu ht
  have g := hi _ (subset_closure (scale x hx _ hp))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ u ht.ne] at g
  exact lt_irrefl _ g

open Finset
variable {Y : Type} [Fintype Y]

/-- The reciprocal column scales may be unbounded. Only the scaled row
sum enters the cost of an additive error on the unscaled identity. -/
theorem residual (w b f m : Y → ℝ) (C δ : ℝ)
    (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (cap : ∀ y, |w y| ≤ C)
    (pos : ∀ y, 0 ≤ b y)
    (low : ∀ y, 1 ≤ f y)
    (err : ∀ y, |f y + m y| ≤ δ)
    (ann : ∑ y, w y * (b y * m y) = 0) :
    |∑ y, w y * (b y * f y)| ≤ C * δ * ∑ y, b y * f y := by
  calc
    _ = |∑ y, w y * (b y * (f y + m y))| := by
      simp_rw [mul_add, sum_add_distrib, ann, add_zero]
    _ ≤ ∑ y, |w y * (b y * (f y + m y))| := abs_sum_le_sum_abs _ _
    _ ≤ C * δ * ∑ y, b y * f y := by
      rw [mul_sum]
      refine sum_le_sum (fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (pos y)]
      calc
        _ ≤ C * (b y * δ) := mul_le_mul (cap y)
          (mul_le_mul_of_nonneg_left (err y) (pos y))
          (mul_nonneg (pos y) (abs_nonneg _)) hc
        _ = C * δ * b y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pos y) (low y)) (mul_nonneg hc hd)

#print axioms approximate
#print axioms residual
end BalancingAnApproximateRefutation
