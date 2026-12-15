import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeakLateQueryClock

/-- The scalar envelope used along the changing exponential weight. -/
theorem envelope (K a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h1 : d ≤ 1) (rel : K^2 ≤ b*(b+a)) :
    2*K*Real.sqrt (d*(1-d)) - a*d ≤ b := by
  have h : 0 ≤ d*(1-d) := mul_nonneg hd (sub_nonneg.mpr h1)
  have hr := mul_le_mul_of_nonneg_right rel h
  have sq : (2*K*Real.sqrt (d*(1-d)))^2 ≤ (b+a*d)^2 := by
    rw [mul_pow, Real.sq_sqrt h]
    linarith only [hr, sq_nonneg (b - (2*b+a)*d)]
  have hpos : 0 ≤ b+a*d := add_nonneg hb (mul_nonneg ha hd)
  by_contra! ht
  have g : b+a*d < 2*K*Real.sqrt (d*(1-d)) := by linarith
  have u := mul_self_lt_mul_self hpos g
  linarith only [sq, u]

/-- Compare two capped durations using the duration itself as a statistic. -/
theorem compare_means (u v k c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ≤ 1/2) (h : u-v ≤ k+c*(u+v)) :
    u ≤ 3*v+2*k := by
  linarith only [h, mul_le_mul_of_nonneg_right hc (add_nonneg hu hv)]

/-- The Hermitian part of the tilted cost pays at least half the live mass. -/
theorem positive_price (c : ℝ) (h : 0 ≤ c) (hc : c ≤ 1/8) :
    (1:ℝ)/2 ≤ 1-2*c-c^2 := by
  nlinarith

#print axioms envelope
#print axioms compare_means
#print axioms positive_price
end WeakLateQueryClock
