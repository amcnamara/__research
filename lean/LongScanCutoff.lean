import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace LongScanCutoff

-- Counts on the two data banks, before the optional hub pair.
theorem pivot_lower (a b : ℝ) :
    (a + b) / 2 - 1 - (a-b)^2 / 16 ≤ min a b := by
  apply le_min
  · nlinarith [sq_nonneg (a-b+4)]
  · nlinarith [sq_nonneg (a-b-4)]

theorem pivot_upper (a b : ℝ) :
    min a b ≤ (a+b)/2 := by
  linarith [min_le_left a b, min_le_right a b]

variable {I : Type} [Fintype I]

-- Sum over the 64 choices of literal signs on one set of 29 data edges.
theorem frame_lower (a b : I → ℝ) (L D : ℝ)
    (h₀ : ∑ _i : I, (1:ℝ) = 64)
    (h₁ : ∑ i, (a i + b i) = 32 * L)
    (h₂ : ∑ i, (a i - b i)^2 = 16*(L+D^2)) :
    15*L - 64 - D^2 ≤ ∑ i, min (a i) (b i) := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pivot_lower (a i) (b i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    h₀] at h
  simp only [div_eq_mul_inv, ← Finset.sum_mul, h₁, h₂] at h
  linarith

-- The witness cost C already includes the surviving spectator rows.
theorem low (C F n : ℝ) (pos : 0 < n)
    (price : C ≤ 16*F + 61*n) (low : 3*F ≤ 58*n) :
    C < 45 / 16 * (134*n) := by
  linarith

theorem high (C F A n : ℝ) (pos : 0 < n)
    (price : 15*F - 128*n - A ≤ C) (spread : A ≤ 48*n)
    (high : 116*n ≤ 3*F) : 45 / 16 * (134*n) < C := by
  linarith

-- Exact symmetry under the alternating translation. Both tails have mass q.
theorem tail (var q : ℝ) (energy : (1:ℝ)/36 + 4*72/9000 < var)
    (budget : var ≤ (1-2*q)/36 + (2*q)/4) : (72:ℝ)/1000 < q := by
  linarith

end LongScanCutoff

#print axioms LongScanCutoff.pivot_upper
#print axioms LongScanCutoff.frame_lower
#print axioms LongScanCutoff.low
#print axioms LongScanCutoff.high
#print axioms LongScanCutoff.tail
