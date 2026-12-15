import Mathlib

/-! The phase table is fixed for all calls. Distinct histories having
the same residues contribute to one vector before taking inner products. -/
namespace CyclicColumnPhases
open Finset
open scoped InnerProductSpace

/-- Given the shared permutation the two zero-image vector functions
are evaluated on independent, uniform swaps, including the identity. -/
theorem arrival {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : α → E) :
    0 ≤ ∑ i, ∑ j, ⟪v i, v j⟫_ℝ := by
  simp_rw [← inner_sum]
  rw [← sum_inner]
  exact real_inner_self_nonneg

/-- Potential on residue c is zero at zero and m-c elsewhere.
The variable w is m-1; the unnormalised departure flow is leave. -/
theorem departures (T : ℕ) (V leave : ℕ → ℝ) (w D : ℝ)
    (hw : 0 < w) (start : V 0 = 0) (stop : V T ≤ w * D)
    (step : ∀ i < T, w * leave i ≤ V (i+1) - V i + D) :
    (∑ i ∈ range T, leave i) ≤ D + (T:ℝ)*D / w := by
  have h := sum_le_sum (s := range T) (fun i hi => step i (mem_range.mp hi))
  rw [← mul_sum, sum_add_distrib, sum_range_sub, start, sub_zero,
      sum_const, card_range, nsmul_eq_mul] at h
  rw [← sub_le_iff_le_add']
  -- Clear the positive cyclic length.
  rw [le_div_iff₀ hw]
  nlinarith only [h,stop]

/-- g is Q/d. x stands for D+g, with D the maximum loss of overlap. -/
theorem deficit (x g A r : ℝ) (x0 : 0 ≤ x) (g0 : 0 ≤ g) (A0 : 0 ≤ A)
    (loss : x ≤ 2*r + 4*g) (cs : r^2 ≤ A*x) :
    x ≤ 4*A + 8*g := by
  by_cases h : 0 < x
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [mul_le_mul_of_nonneg_right loss x0, cs, sq_nonneg (x-2*r)]
  have hx : x = 0 := le_antisymm (le_of_not_gt h) x0
  rw [hx]
  positivity

/-- A successful batch retains a tensor of the same miss state on both paths.
t is the common attenuation and u is the small rotation parameter. -/
theorem rotate (u t x y : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1/8)
    (lo : 1-u^2 ≤ t) (hi : t ≤ 1) (x0 : 7/8 ≤ x)
    (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    x-2*u ≤ t*(x-u*y) ∧ y+u/2 ≤ t*(u*x+(1-u^2)*y) := by
  have u2 : u^2 ≤ u/8 := by nlinarith
  have t0 : 0 ≤ t := by linarith
  have xloss := mul_le_mul_of_nonneg_right (show 1-t ≤ u^2 by linarith)
      (show 0 ≤ x by linarith)
  have xbound := mul_le_mul_of_nonneg_left x1 (sq_nonneg u)
  have yloss : t * u * y ≤ u := by
    nlinarith [mul_le_mul_of_nonneg_right hi u0,
      mul_le_mul_of_nonneg_left y1 (mul_nonneg t0 u0)]
  refine ⟨by nlinarith only [xloss,xbound,yloss,u2,u0], ?_⟩
  have raise := mul_le_mul_of_nonneg_left x0 (mul_nonneg t0 u0)
  have eff : 7/8 * u ≤ t*u :=
    mul_le_mul_of_nonneg_right (by linarith) u0
  have e : 1-t*(1-u^2) ≤ 2*u^2 := by
    nlinarith only [lo,mul_le_mul_of_nonneg_right hi (sq_nonneg u)]
  nlinarith only [raise,eff,u2,u0,mul_le_mul_of_nonneg_right e y0,
    mul_le_mul_of_nonneg_left y1 (sq_nonneg u)]

#print axioms arrival
#print axioms departures
#print axioms deficit
#print axioms rotate
end CyclicColumnPhases
