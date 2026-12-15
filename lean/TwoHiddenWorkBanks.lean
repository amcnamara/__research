import Mathlib

/-! Two independent banks of column phases. All masses below refer to
the raw algorithm before conditioning on either of the success flags. -/
namespace TwoHiddenWorkBanks
open Finset

/-- Each occurrence of a nonpositive post-shift address in a forward
slot consumes a negative count. Inverse slots create at most one. -/
theorem reservoir (T : ℕ) (store consume deposit : ℕ → ℝ) (R : ℝ)
    (start : store 0 = 0) (finish : 0 ≤ store T)
    (slots : ∀ i < T, consume i ≤ store i - store (i+1) + deposit i)
    (budget : ∑ i ∈ range T, deposit i ≤ R) :
    ∑ i ∈ range T, consume i ≤ R := by
  have h := sum_le_sum (s := range T) (fun i hi => slots i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub', start] at h
  linarith only [h, finish, budget]

/-- Squared bank mass from the two address classes. The second term
uses at most Q positive addresses and total active mass at most Q. -/
theorem bank (mass neg pos t : ℝ)
    (input : mass ≤ neg + pos) (low : 0 ≤ mass)
    (hn : neg ≤ t) (hp : pos ≤ 1) :
    mass^2 ≤ 2*(t^2+1) := by
  have h : mass ≤ t+1 := by linarith
  have h' : mass^2 ≤ (t+1)^2 :=
    pow_le_pow_left₀ low h 2
  nlinarith [sq_nonneg (t-1)]

/-- t is sqrt(R), x and y are the forward bank lengths in
the empty and marked purification. The cross term costs 1 more
on the marked addresses with strictly positive frequency. -/
theorem overlap (t s R x y loss : ℝ)
    (h : t^2 = R) (hp : 0 ≤ t) (hs : 0 ≤ s)
    (hx : x ≤ t+1) (hy : y ≤ t+1) (px : 0 ≤ x)
    (cost : loss ≤ 2*s*R + s*(x*y+1) + s*(y+x*t+1)) :
    loss ≤ 6*s*(R+1) := by
  have a : x*y ≤ 2*R+2 := by
    have ha := mul_le_mul_of_nonneg_left hy px
    have hb := mul_le_mul_of_nonneg_right hx (show 0 ≤ t+1 by positivity)
    nlinarith [sq_nonneg (t-1)]
  have b : y+x*t ≤ 2*R+2 := by
    nlinarith [sq_nonneg (t-1), mul_le_mul_of_nonneg_right hx hp]
  linarith only [cost, mul_le_mul_of_nonneg_left a hs, mul_le_mul_of_nonneg_left b hs]

/-- A constant fraction of κ requires guessing the address. h is
the reciprocal bank size. Choose it small compared with ε s². -/
theorem threshold (h ε s R guess success : ℝ)
    (pos : 0 < s) (small : (2+2*s^2)*h ≤ ε*s^2/8)
    (rate : ε*(s^2/4) ≤ success)
    (read : success ≤ 2*h+s^2*guess)
    (hidden : guess ≤ 2*h+24*s*(R+1)) :
    ε ≤ 192*s*(R+1) := by
  apply le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)
  linarith only [small, rate, read, mul_le_mul_of_nonneg_left hidden (sq_nonneg s)]

#print axioms reservoir
#print axioms bank
#print axioms overlap
#print axioms threshold
end TwoHiddenWorkBanks
