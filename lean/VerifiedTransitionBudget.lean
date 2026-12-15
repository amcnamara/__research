import Mathlib

/-! Bounds for a scalar phase sampled before a fixed verifier mixer. -/

namespace VerifiedTransitionBudget

open Finset

/-- Charge the singular values on an orthogonal projection of rank at most r. -/
theorem captured {r : ℕ} (s : Fin r → ℝ) (x tail kept : ℝ)
    (hx : 0 ≤ x)
    (err : (r:ℝ) * ∑ j, (s j)^2 ≤ x^2/16)
    (budget : tail ≤ x/4)
    (traceLoss : x ≤ kept + (∑ j, s j) + tail) :
    x/2 ≤ kept := by
  have h : (∑ j, s j)^2 ≤ (r:ℝ) * ∑ j, (s j)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) s
  have a : ∑ j, s j ≤ x/4 := by nlinarith [h.trans err]
  linarith

/-- Radial smoothing has small deficit even when the overlap vanishes. -/
theorem radial (z b t : ℝ) (hz : 0 ≤ z) (hb : 0 < b)
    (ht : 0 < t) (root : t^2 = z^2+b^2) :
    0 ≤ z-z^2/t ∧ z-z^2/t ≤ b := by
  have low : z ≤ t := by nlinarith
  have high : t ≤ z+b := by nlinarith
  constructor
  · rw [le_sub_iff_add_le, zero_add, div_le_iff₀ ht]
    nlinarith
  · rw [sub_le_comm, le_div_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right high hz]

/-- Spherical first moment and a retained trace, including smoothing and error. -/
theorem amplitude (x c u kept total : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (moment : u^2 ≤ c^2*x^2/512)
    (good : x/2 ≤ kept) (account : c*kept/4-u/4-u/2 ≤ total) :
    u ≤ total := by
  have h : 16*u ≤ c*x := by nlinarith [mul_nonneg hc hx, sq_nonneg u]
  linarith [mul_le_mul_of_nonneg_left good hc,mul_nonneg hc hx]

theorem mass (r p u total : ℝ)
    (hr : 0 < r) (hu : 0 ≤ u) (sq : u^2=p^2/(65536*r))
    (h : u ≤ total) : p^2/(131072*r) ≤ (1/2)*total^2 := by
  have bound := pow_le_pow_left₀ hu h 2
  calc
    p^2/(131072*r) = (1/2)*(p^2/(65536*r)) := by field_simp; left; ring
    _ ≤ _ := by rw [← sq]; linarith

/-- One input-independent direction, against a uniform family of subsets.
Each label has the same inclusion weight. -/
theorem hidden {ι γ : Type} [Fintype ι] [Nonempty ι]
    (S : ι → Finset γ) (f : ι → γ → ℂ) (r d : ℝ)
    (weight : γ → ℝ) (size : ∀ i, ((S i).card : ℝ) = r)
    (bound : ∀ i j, ‖f i j‖^2 ≤ weight j)
    (cover : (∑ i, ∑ j ∈ S i, weight j) ≤ d) :
    ∑ i, ‖∑ j ∈ S i, f i j‖^2 ≤ r*d := by
  calc
    _ ≤ ∑ i, r * (∑ j ∈ S i, weight j) := by
      apply sum_le_sum
      intro i _
      have c : (∑ j ∈ S i, ‖f i j‖)^2 ≤
          ((S i).card:ℝ) * ∑ j ∈ S i, ‖f i j‖^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq (S i) (fun _ => (1 : ℝ)) (fun j => ‖f i j‖)
      rw [← size i]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (c.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => bound i j) (by positivity)))
    _ ≤ _ := by
      rw [← mul_sum]
      have hr := size (Classical.choice (inferInstance : Nonempty ι))
      exact mul_le_mul_of_nonneg_left cover (by rw [← hr]; positivity)

#print axioms captured
#print axioms radial
#print axioms amplitude
#print axioms mass
#print axioms hidden
end VerifiedTransitionBudget
