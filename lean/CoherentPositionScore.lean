import Mathlib.Tactic

namespace CoherentPositionScore
open Finset

/-- When the phase average has modulus at most one half, geometric prices
    are at least a quarter. Move both endpoints of each price inequality. -/
theorem move (x y a b c c' : ℝ) (hx : 1/4 ≤ x) (hy : 1/4 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (old : c^2 ≤ x*y)
    (chord : c'^2 ≤ c^2+a+b) :
    c'^2 ≤ (x+4*a)*(y+4*b) := by
  nlinarith only [old, chord, mul_nonneg ha hb, mul_le_mul_of_nonneg_left hx hb,
    mul_le_mul_of_nonneg_left hy ha]

/-- Each row allocates a unit mass. -/
theorem score {ι : Type*} [Fintype ι] (u : ι → ι → ℝ)
    (hu : ∀ i, ∑ j, (u i j)^2 = 1) :
    (∑ i, ∑ j, u i j*u j i) ≤ (Fintype.card ι : ℝ) := by
  have h : (∑ i, ∑ j, u i j*u j i) ≤
      ∑ i, ∑ j, ((u i j)^2 + (u j i)^2)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    nlinarith only [sq_nonneg (u i j-u j i)]
  have a : (∑ i, ∑ j, (u i j)^2) = (Fintype.card ι : ℝ) := by simp [hu]
  have b : (∑ i, ∑ j, (u j i)^2) = (Fintype.card ι : ℝ) := by
    rw [sum_comm]; exact a
  simp_rw [← sum_div, sum_add_distrib] at h
  linarith only [h,a,b]

/-- Square-root amplitudes of rounded probabilities. -/
theorem rounded (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ |p-q| := by
  rcases le_total p q with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg p)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg q)]

/-- For different nontrivial counts one moved state meets the old state
    in each of two independent banks. -/
theorem erase (a : ℝ) : 1-2*a ≤ (1-a)^2 := by
  nlinarith only [sq_nonneg a]

/-- A step toward a row maximizing the linearization of the smoothed score. -/
theorem step (gap gap' η err L : ℝ) (hη : 0 ≤ η)
    (cost : gap' ≤ gap - η*(gap-err) + L*η^2)
    (small : L*η ≤ err) :
    gap' ≤ (1-η)*gap + 2*η*err := by
  nlinarith only [cost, mul_le_mul_of_nonneg_left small hη]

end CoherentPositionScore
