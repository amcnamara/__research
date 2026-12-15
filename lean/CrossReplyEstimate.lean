import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A four-reply inequality with a spectral projection on Bob's side.
The projections need not commute with one another. Each must commute
with Alice's deficit operators also at the other three replies.

The protocol reduction, the spectral calculus and the harmonic comparison
are supplied in the working note. The scalar proof clears the denominator,
so the simultaneous zero eigenvalue needs no division convention here.
-/

open scoped RealInnerProductSpace
open Finset

namespace CrossReplyEstimate

noncomputable def price (f q : ℝ) : ℝ :=
  401/360 - 4*f/3 - 3*max 0 (3/40-f) + (f-31/40)*q

private theorem polynomial (z : ℝ) (h : z^2 ≤ 1) :
    (1-z^2)^2 ≤ 401/360-8/75*(z+1)^2 ∧
    (1-z^2)^2 ≤ 8/9+2/15*(z+1)^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)
  constructor
  · by_cases he : z^2 ≤ 1/4
    · nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg z),
        sq_nonneg (493*z-32)]
    · have hz : 0 ≤ 2*z^2-z := by
        nlinarith only [he, sq_nonneg (z-1/2)]
      nlinarith only [hz, h1, sq_nonneg z]
  · nlinarith only [h1, sq_nonneg (17*z+2)]

private theorem envelope (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2) :
    y^2*(2-y)^2 ≤ price (2/25*y^2) 0 := by
  have h := polynomial (y-1) (by nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy')])
  unfold price
  rcases le_total (3/40-2/25*y^2) 0 with he|he
  · rw [max_eq_left he]
    linarith only [h.1]
  · rw [max_eq_right he]
    linarith only [h.2]

private theorem tiny (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 25/2) :
    0 ≤ price (2/25*x) 1 ∧ (x ≤ 4 → 1/9 ≤ price (2/25*x) 1) := by
  unfold price
  rcases le_total (3/40-2/25*x) 0 with he|he
  · rw [max_eq_left he]
    constructor
    · linarith
    · intro h4; linarith
  · rw [max_eq_right he]
    constructor
    · linarith
    · intro; linarith

/-- The dimensionless scalar bound with x = f/t and z = g/t. -/
theorem normalized (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 25/2) (hz : 0 ≤ z) :
    (4-x-z)*x*z ≤ (x+z)*price (2/25*x) (if z ≤ 1/36 then 1 else 0) := by
  have hsum : 0 ≤ x+z := by positivity
  have hcrude : (4-x-z)*x*z ≤ (x+z)*((4-x)*z) := by
    nlinarith only [sq_nonneg z]
  split_ifs with e
  · refine hcrude.trans (mul_le_mul_of_nonneg_left ?_ hsum)
    have h := tiny x hx hx'
    by_cases hh : x ≤ 4
    · exact le_trans (by nlinarith [mul_nonneg hx hz]) (h.2 hh)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz) h.1
  · by_cases hh : x ≤ 4
    · let y := Real.sqrt x
      have hy : 0 ≤ y := Real.sqrt_nonneg _
      have he : y^2 = x := Real.sq_sqrt hx
      have hv := envelope y hy (by nlinarith)
      rw [he] at hv
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hsum)
      rw [← he]
      nlinarith only [sq_nonneg (y*(z-y*(2-y)))]
    · refine hcrude.trans (mul_le_mul_of_nonneg_left ?_ hsum)
      unfold price
      rw [max_eq_left (by linarith : 3/40-2/25*x ≤ 0)]
      nlinarith only [hx', mul_nonneg (show 0 ≤ x-4 by linarith) (show 0 ≤ z-1/36 by linarith)]

/-- The harmonic mean majorant at t = 2/25. -/
theorem spectral (f g : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) (hg : 0 ≤ g) :
    4*(2/25)*f*g - f*g*(f+g) ≤
      (2/25)^2 * (f+g) * price f (if g ≤ (2/25)/36 then 1 else 0) := by
  have h := normalized (25/2*f) (25/2*g) (by positivity) (by linarith) (by positivity)
  have hq : 25/2*g ≤ 1/36 ↔ g ≤ (2/25)/36 := by constructor <;> intro <;> linarith
  simp only [show 2/25*(25/2*f) = f by ring, hq] at h
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- D is any positive lower-tail allowance for F. In the application
it is the positive part of (3/40) I - F. No commutation within F is needed. -/
structure Data (F D Q : Fin 4 → E →ₗ[ℝ] E) : Prop where
  total : ∀ x, ∑ i, F i x = x
  positive : ∀ i x, 0 ≤ ⟪x, D i x⟫
  deficit : ∀ i x, 3/40 * ⟪x,x⟫ - ⟪x, F i x⟫ ≤ ⟪x, D i x⟫
  twice : ∀ j x, Q j (Q j x) = Q j x
  adj : ∀ j x y, ⟪Q j x, y⟫ = ⟪x, Q j y⟫
  commute : ∀ i j x, Q j (D i x) = D i (Q j x)

variable {F D Q : Fin 4 → E →ₗ[ℝ] E}

theorem compress (a : Data F D Q) (i j : Fin 4) (w : E) :
    ⟪Q j w, D i (Q j w)⟫ ≤ ⟪w, D i w⟫ := by
  have l : ⟪Q j w, D i w⟫ = ⟪w, D i (Q j w)⟫ := by
    rw [a.adj, a.commute]
  have r : ⟪Q j w, D i (Q j w)⟫ = ⟪w, D i (Q j w)⟫ := by
    rw [a.adj, a.commute, a.twice]
  have h := a.positive i (w - Q j w)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, l, r] at h
  linarith only [h,r]

theorem oneColumn (a : Data F D Q) (j : Fin 4) (w : E) :
    ⟪Q j w, F j (Q j w)⟫ - 31/40 * ⟪Q j w, Q j w⟫ ≤
      (∑ i, ⟪w, D i w⟫) - ⟪w, D j w⟫ := by
  have h := sum_le_sum (s := univ.erase j) fun i _ =>
    (a.deficit i (Q j w)).trans (compress a i j w)
  rw [sum_erase_eq_sub (mem_univ j), sum_erase_eq_sub (mem_univ j),
    sum_sub_distrib, ← inner_sum, a.total] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- Price of all Bob tests, retaining the three other Alice means at each reply. -/
theorem cross (a : Data F D Q) (w : E) :
    (∑ j, (⟪Q j w, F j (Q j w)⟫ - 31/40 * ⟪Q j w, Q j w⟫)) ≤
      3 * ∑ i, ⟪w, D i w⟫ := by
  have h := sum_le_sum (s := univ) fun j _ => oneColumn a j w
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h ⊢
  linarith only [h]

/-- Sum of the four scalar majorants after taking expectations. -/
theorem aggregate (a : Data F D Q) (w : E) (hw : ⟪w,w⟫ = 1)
    (h b : Fin 4 → ℝ)
    (cost : ∀ j, 2*(2/25)*h j - b j ≤ (2/25)^2 *
      (401/360 - 4*⟪w,F j w⟫/3 - 3*⟪w,D j w⟫ +
      (⟪Q j w, F j (Q j w)⟫ - 31/40 * ⟪Q j w, Q j w⟫))) :
    2*(2/25)*(∑ j, h j) - ∑ j, b j ≤ (2/25)^2 * (281/90) := by
  have hfg : (∑ j, ⟪w,F j w⟫) = 1 := by rw [← inner_sum, a.total, hw]
  have hh := sum_le_sum (s := univ) fun j _ => cost j
  have hc := cross a w
  simp only [← mul_sum, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hfg] at hh hc
  linarith only [hh, hc]

/-- Balanced error at 13 for four feedback strings and four replies. -/
theorem thirteen (s e : ℝ) (hs : s ≤ 1)
    (h : 2*(2/25)*(s/4) - ((s+12*e)/13)/4 ≤ (2/25)^2 * (281/90)) :
    1151/675000 ≤ (1-s+e)/2 := by linarith

/-- A conclusive one-way protocol gives b = s/13. -/
theorem conclusive (s : ℝ)
    (h : 2*(2/25)*s - s/13 ≤ (2/25)^2 * (281/90)) :
    s ≤ 7306/30375 := by linarith

/-- Advantage between uniform equal and independent inputs. -/
theorem split (s b : ℝ) (hs : s ≤ 1)
    (h : 2*(2/25)*(s/4) - b/4 ≤ (2/25)^2 * (281/90)) :
    s-b ≤ 1-2252/28125 := by linarith

/-- The list-size correction is at most 1/(2*(N-1)). -/
theorem score (s b N : ℝ) (hN : 1 < N) (h : s-b ≤ 1-2252/28125) :
    1/2 + N/(2*(N-1))*(s-b) ≤ 26999/28125 + 1/(2*(N-1)) := by
  have hp : 0 < N-1 := by linarith
  rw [div_mul_eq_mul_div]
  have hm : (0:ℝ) < 2*(N-1) := by positivity
  have hh : (N*(s-b)-1)/(2*(N-1)) ≤ 26999/28125 - 1/2 := by
    apply (div_le_iff₀ hm).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ N by linarith)]
  rw [sub_div] at hh
  linarith only [hh]

end CrossReplyEstimate

#print axioms CrossReplyEstimate.normalized
#print axioms CrossReplyEstimate.spectral
#print axioms CrossReplyEstimate.compress
#print axioms CrossReplyEstimate.oneColumn
#print axioms CrossReplyEstimate.cross
#print axioms CrossReplyEstimate.aggregate
#print axioms CrossReplyEstimate.thirteen
#print axioms CrossReplyEstimate.conclusive
#print axioms CrossReplyEstimate.split
#print axioms CrossReplyEstimate.score
