import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TaggedExchangeGap

/-- Sharp comparison on the two physical input laws, given the two
Cauchy inequalities for the identity and signed exchange blocks. -/
theorem transfer {k p q a b : ℝ} (hk : 4 ≤ k)
    (p₀ : 0 ≤ p) (p₁ : p ≤ 1) (q₀ : 0 ≤ q) (q₁ : q ≤ 1)
    (identity : a ≤ Real.sqrt p * Real.sqrt q)
    (swap : k * |b-a| ≤ Real.sqrt (1-p) * Real.sqrt (1-q)) :
    3*(1-a) ≤ 4*(1-b) := by
  have h₀ : 2*a ≤ p + q := by
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q),
      Real.sq_sqrt p₀, Real.sq_sqrt q₀]
  have h₁ : 2*k*|b-a| ≤ (1-p) + (1-q) := by
    nlinarith [sq_nonneg (Real.sqrt (1-p) - Real.sqrt (1-q)),
      Real.sq_sqrt (sub_nonneg.mpr p₁), Real.sq_sqrt (sub_nonneg.mpr q₁)]
  have h₂ := mul_le_mul_of_nonneg_right hk (abs_nonneg (b-a))
  linarith [le_abs_self (b-a)]

theorem oneStep {d s y x : ℝ} (err : 0 ≤ d) (root : 0 ≤ s)
    (move : 3*y^2 ≤ 4*(2*Real.sqrt 2*d + Real.sqrt 2*s)^2)
    (dist : x ≤ d+y) : x ≤ 5*d + 2*s := by
  have h : y ≤ 2*(2*d+s) := by
    have two : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    rw [show 2*Real.sqrt 2*d + Real.sqrt 2*s =
      Real.sqrt 2*(2*d+s) by ring, mul_pow,two] at move
    nlinarith [sq_nonneg (2*d+s)]
  linarith

theorem accumulate {d : ℕ → ℝ} {s : ℝ}
    (start : d 0 = 0) (step : ∀ i, d (i+1) ≤ 5*d i + 2*s)
    (t : ℕ) : 2*d t ≤ (5^t-1)*s := by
  induction t with
  | zero => simp [start]
  | succ i ih =>
    rw [pow_succ]
    linear_combination 2*step i + 5*ih

theorem gap {E s d c u v : ℝ} (hc : 1 ≤ c) (hu : 1 ≤ u)
    (price : E = s^2) (small : 2*d ≤ u*s) (charge : (5:ℝ)/2 - c*d ≤ v)
    (extra : v - 2 ≤ E) :
    1 ≤ (2*c*u)^2*E := by
  have hc' : 0 < c := by linarith
  have high : 1 ≤ 2*c*u := by nlinarith
  by_cases h : 1 ≤ 2*c*u*s
  · rw [price, ← mul_pow]
    nlinarith
  · have t := mul_le_mul_of_nonneg_left small hc'.le
    have : (1:ℝ)/4 ≤ E := by linarith
    -- Enlarge the elementary factor to account for the quarter-bit case.
    have : 2 ≤ 2*c*u := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ (2*c*u)^2-4 by nlinarith)
                          (show 0 ≤ E by nlinarith)]

end TaggedExchangeGap
#print axioms TaggedExchangeGap.transfer
#print axioms TaggedExchangeGap.oneStep
#print axioms TaggedExchangeGap.accumulate
#print axioms TaggedExchangeGap.gap
