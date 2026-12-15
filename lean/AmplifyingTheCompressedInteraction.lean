import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Singular values of the good block after an odd number of calls. -/
namespace AmplifiedInteraction
open Real

noncomputable def kernel (n : ℕ) (x : ℝ) :=
  1 + 2 * ∑ k ∈ Finset.range n, cos (2 * ((k : ℝ) + 1) * x)

theorem odd_sine (n : ℕ) (x : ℝ) :
    sin ((2 * (n : ℝ) + 1) * x) = sin x * kernel n x := by
  unfold kernel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have step :
        sin ((2 * ((n : ℝ) + 1) + 1) * x) - sin ((2 * (n : ℝ) + 1) * x) =
          2 * cos (2 * ((n : ℝ) + 1) * x) * sin x := by
      rw [show (2 * ((n : ℝ) + 1) + 1) * x = 2 * ((n : ℝ) + 1) * x + x by ring,
          show (2 * (n : ℝ) + 1) * x = 2 * ((n : ℝ) + 1) * x - x by ring,
          Real.sin_add, Real.sin_sub]
      ring
    linear_combination step + ih

theorem kernel_anti {n : ℕ} {u θ : ℝ} (hu : 0 ≤ u) (h : u ≤ θ)
    (hm : (2 * (n : ℝ) + 1) * θ = π / 2) : kernel n θ ≤ kernel n u := by
  have ht : 0 ≤ θ := hu.trans h
  unfold kernel
  gcongr with k hk
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · have hkn : (k : ℝ) + 1 ≤ n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hkn ht]
  · gcongr

theorem amplify {n : ℕ} {u θ σ : ℝ} (hu : 0 ≤ u) (h : u ≤ θ)
    (hm : (2 * (n : ℝ) + 1) * θ = π / 2)
    (hs : sin u = σ * sin θ) : σ ≤ sin ((2 * (n : ℝ) + 1) * u) := by
  have ht : 0 ≤ θ := hu.trans h
  have hu' : u ≤ π := by
    nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht]
  have hr := odd_sine n θ
  rw [hm, Real.sin_pi_div_two] at hr
  rw [odd_sine]
  calc
    σ = sin u * kernel n θ := by rw [hs, mul_assoc, ← hr, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_anti hu h hm)
      (Real.sin_nonneg_of_nonneg_of_le_pi hu hu')

/-- Keep the entire isometric output, including the unamplified component. -/
theorem residual {n : ℕ} {u θ σ : ℝ} (hu : 0 ≤ u) (h : u ≤ θ)
    (hm : (2 * (n : ℝ) + 1) * θ = π / 2) (hσ : 0 ≤ σ)
    (hs : sin u = σ * sin θ) :
    (sin ((2 * (n : ℝ) + 1) * u) - σ)^2 +
      cos ((2 * (n : ℝ) + 1) * u)^2 ≤ 1 - σ^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (amplify hu h hm hs) hσ
  nlinarith [Real.sin_sq_add_cos_sq ((2 * (n : ℝ) + 1) * u)]

end AmplifiedInteraction
