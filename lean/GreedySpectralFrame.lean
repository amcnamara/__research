import Mathlib.Tactic

namespace GreedySpectralFrame
open Finset

/-- The part left over on both sides of a rectangular block. -/
theorem rectangular (l r q p : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ranks : r-l=p-q) :
    min l r = r - max (p-q) 0 ∧ (min l r)^2 ≤ l*r := by
  rcases le_total l r with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : 0 ≤ p-q)]
    exact ⟨by linarith,by nlinarith⟩
  · rw [min_eq_right h,max_eq_right (by linarith : p-q ≤ 0)]
    exact ⟨by linarith,by nlinarith⟩

/-- Sum the unnormalized products after averaging the perturbation. -/
theorem curvature {ι : Type*} [Fintype ι] (l r : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, min (l i) (r i))^2 ≤
    (Fintype.card ι : ℝ) * ∑ i, l i * r i := by
  let v := fun i => min (l i) (r i)
  have t : ∑ i, ∑ j, v i * v j ≤ ∑ i, ∑ j, (l i*r i+l j*r j)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h (k : ι) : (v k)^2 ≤ l k * r k :=
      (rectangular (l k) (r k) (l k) (r k) (hl k) (hr k) rfl).2
    nlinarith only [sq_nonneg (v i - v j), h i, h j]
  have u : (∑ i, v i)^2 = ∑ i, ∑ j, v i * v j := by
    rw [sq,sum_mul]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  change (∑ i, v i)^2 ≤ _
  rw [u]
  apply t.trans
  simp_rw [← sum_div, sum_add_distrib]
  simp [← mul_sum]


/-- The graph norm of a perturbation along a unit disk is controlled. -/
theorem graphNorm (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eu : e ≤ a+b) (he : 0 ≤ e) :
    a^2+e^2 ≤ 3*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

/-- Discretization and two score errors still leave strict progress. -/
theorem progress (s u v w x : ℝ) (hs : 0 < s)
    (circle : 127*s/9 ≤ u) (mesh : u ≤ v + s)
    (trial : v ≤ w + s) (chosen : w ≤ x + s) :
    10*s ≤ x := by
  linarith

/-- Extra clocks beyond the spectral construction are unnecessary. -/
theorem stop (a : ℝ) (ha : 1 ≤ a) :
    Real.log (1 + (16*a^2)^2) < 160*a := by
  have h : 1 + (16*a^2)^2 ≤ (1+16*a^2)^2 := by nlinarith
  have k : 1+16*a^2 ≤ (1+4*a)^2 := by nlinarith
  apply lt_of_le_of_lt (Real.log_le_log (by positivity) h)
  rw [Real.log_pow]
  have b := Real.log_le_log (by positivity) k
  rw [Real.log_pow] at b
  have c := Real.log_le_sub_one_of_pos (show 0 < 1+4*a by linarith)
  norm_num at *
  linarith

end GreedySpectralFrame
