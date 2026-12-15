import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Scalar steps for the fixed-order prefix game on a hidden affine graph. -/
namespace WeightedOddMaskPrefixes

/-- Dropping half the next equation leaves a positive weight. -/
theorem interior (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ (64/100) * (2/3)) :
    0 < (1/2 - s) / (3/4) ∧ (1/2 - s) / (3/4) ≤ 2/3 := by
  constructor <;> linarith

/-- Knot increments, on intervals whose lengths double. -/
theorem slopes (a b c : ℝ) (hb : 2*b ≤ a) (h : 0 ≤ b) (hc : 0 ≤ c) :
    b-c ≤ 2*(a-b) := by
  linarith

/-- Interpolating two adjacent powers, including the initial interval. -/
theorem split (w t cost lo hi left right mid m n u v : ℝ)
    (hw : 0 ≤ w) (cv : cost ≤ (1-t)*lo + t*hi)
    (concave : (left+right)/2 ≤ mid)
    (child : mid = (1-t)*u + t*v)
    (bottom : m = w*lo + u) (top : n = w*hi + v) :
    w*cost + (left+right)/2 ≤ (1-t)*m + t*n := by
  rw [bottom, top]
  linarith [mul_le_mul_of_nonneg_left cv hw]

/-- The reserved truncation error still leaves the claimed hybrid gain. -/
theorem test (start finish charge error gap : ℝ)
    (lower : charge + error + gap ≤ finish + error)
    (upper : start ≤ charge) :
    gap ≤ finish - start := by
  linarith

#print axioms interior
#print axioms slopes
#print axioms split
#print axioms test
end WeightedOddMaskPrefixes
