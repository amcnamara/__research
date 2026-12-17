import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SelectingRootSubsets
open Finset

/-- After dividing by the desired moment scale, the two estimates on
a residual are proportional to t and to 1 + 1/t. -/
theorem envelope (x t : ℝ) (a : x ≤ t) (b : x*t ≤ t+1) : x ≤ 2 := by
  by_contra! h
  nlinarith only [a,b,h,mul_pos (show 0<x-2 by linarith) (show 0<t-1 by linarith)]

/-- A sample of size s from l indices sees s/l of the mass on average.
Here use any finite law with the prescribed inclusion totals. -/
theorem average (I J : Type*) [Fintype I] [Fintype J] (x : I → ℝ)
    (w : J → I → ℝ) (l s : ℝ)
    (h : ∀ i, l * ∑ j, w j i = Fintype.card J * s) :
    l * ∑ j, ∑ i, w j i * x i = Fintype.card J * s * ∑ i, x i := by
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_mul,← mul_assoc,h]

/-- Once the selected sublist size is capped by the whole list, the
inflation exponent increases by no more than the log count per moment. -/
theorem sublist (l p s h : ℝ) (hl : 0 ≤ l) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hs : s ≤ p/h + 1) (hc : s = l ∨ p/h ≤ s) (hs0 : 0 < s) (hd : 0 < h) :
    s*h ≤ p+h ∧ p*l ≤ s*(p+h*l) := by
  constructor
  · have b := mul_le_mul_of_nonneg_right hs hh
    rwa [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at b
  · rcases hc with eq | g
    · rw [eq]
      nlinarith only [mul_nonneg hh (sq_nonneg l)]
    · have k := (div_le_iff₀ hd).mp g
      nlinarith only [mul_le_mul_of_nonneg_right k hl,mul_nonneg hs0.le hp]

/-- Gaussian acceptance, after the exact conditional odds identity
and the bound on the first absolute moment under that law. -/
theorem drift (u a b : ℝ) (hb : 16 ≤ b) (hu : 0 ≤ u) (ha : 1 ≤ a)
    (h : b*b*u ≥ b*(a-u)-2*(a+u+2)) :
    a ≤ 2*b*u := by
  by_contra! e
  have m : 32*u ≤ 2*b*u := by nlinarith only [mul_le_mul_of_nonneg_right hb hu]
  have f : b*(2*b*u) < b*a := mul_lt_mul_of_pos_left e (by linarith)
  nlinarith only [e,m,f,h,ha,hu,mul_le_mul_of_nonneg_right hb (show 0 ≤ a by linarith)]

theorem positivePart (u z w : ℝ) (hu : w = -u) (hz : z + w ≤ 1) :
    z ≤ u + 1 := by linarith

#print axioms envelope
#print axioms average
#print axioms sublist
#print axioms drift
#print axioms positivePart
end SelectingRootSubsets
