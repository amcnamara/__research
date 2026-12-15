import Mathlib.Tactic

/- Finite steps in the sharp lower bound for a game with a common discarded pair. -/
namespace DiscardingEntanglement
open Finset

variable {ι : Type*} [Fintype ι]

/-- The output moment is common after completing the missing factors separately
    for each test. The term surviving on the input is the weighted variance. -/
theorem centered (p a : ι → ℝ) (m r : ℝ)
    (hp : ∑ i, p i = 1) (hm : ∑ i, p i * a i = m) :
    ∑ i, p i * (a i - m) * (a i - r) = ∑ i, p i * (a i - m)^2 := by
  have h : ∑ i, p i * (a i - m) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hm, hp]
    ring
  calc
    _ = (∑ i, p i * (a i - m)^2) + (∑ i, p i * (a i - m)) * (m - r) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [h]; ring

/-- The row projections are orthogonal, so the sharp bound uses the l2 norm
    of their errors. -/
theorem spread (p a e : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, Real.sqrt (p i) * |a i| * e i)^2 ≤
      (∑ i, p i * (a i)^2) * ∑ i, (e i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i) * |a i|) e
  simpa only [mul_pow, sq_abs, Real.sq_sqrt (hp _)] using h

/-- In the old eigenbasis q is a bit and p is the diagonal of the aligned
    projector. The squared leakage is p + q - 2pq on that eigenvector. -/
theorem leakage (p q z : ℝ) (hp : 0 ≤ p) (h : p ≤ 1) (hq : q = 0 ∨ q = 1) :
    |(p - q) * z| = (p + q - 2*p*q) * |z| := by
  rw [abs_mul]
  rcases hq with rfl|rfl
  · simp [abs_of_nonneg hp]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- Chord length z between imaginary powers is at most two, and at most
    the angle on positive radii. Neither radius needs a positive floor. -/
theorem phase (x y z t : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : z ≤ 2)
    (hg : 0 < x → 0 < y → z ≤ 2 * t * |Real.log x - Real.log y|) :
    x * z ≤ (2 + 2 * t) * |x - y| := by
  have rad (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) :
      a * |Real.log b - Real.log a| ≤ b - a := by
    have h := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hb) ha)
    rw [Real.log_div (ha.trans_le hb).ne' ha.ne'] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hb))]
    apply (mul_le_mul_of_nonneg_left h ha.le).trans
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
  rcases hx.eq_or_lt with rfl|hx
  · rw [zero_mul]
    positivity
  rcases hy.eq_or_lt with rfl|hy
  · rw [sub_zero, abs_of_pos hx]
    nlinarith
  have hi := hg hx hy
  rcases le_total x y with h|h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_sub_comm (Real.log x)] at hi
    have H := mul_le_mul_of_nonneg_left (rad x y hx h) ht
    nlinarith [mul_le_mul_of_nonneg_left hi hx.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have H := mul_le_mul_of_nonneg_left (rad y x hy h) ht
    nlinarith [mul_le_mul_of_nonneg_left hi hy.le,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]

end DiscardingEntanglement
