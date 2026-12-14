import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace HiddenProductWord

/-- Mass left in one baseline component after paying one conditional weight. -/
theorem remaining_mass (p a w b c : ℝ)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hw : w ≤ 2) (hb : 0 ≤ b)
    (paid : 2*p ≤ a*c) (conditional : c*b ≤ 1) :
    0 ≤ a-p*w*b := by
  have t : p*w ≤ a*c := le_trans (by nlinarith : p*w ≤ 2*p) paid
  have h := mul_le_mul_of_nonneg_right t hb
  have k := mul_le_mul_of_nonneg_left conditional ha
  linarith only [h, k]

/-- A varying bit in the product fiber sees three points or one point. -/
theorem local_decay (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1/2) :
    |p - (1-p)/3| ≤ 1/3 ∧ |(1-p)/3 - p| ≤ 1/3 := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Convert expected planted mass to the frequency of a heavy target. -/
theorem frequency (q t e : ℝ)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (lo : 2*t ≤ e) (hi : e ≤ q+(1-q)*t) :
    t ≤ q := by
  nlinarith

/-- Expected first-order lower bound. -/
theorem first_order (u v : ℝ) (h : ∀ a : ℝ, 0 ≤ u-2*a*v+a^2) : v^2 ≤ u := by
  linarith [h v]

#print axioms remaining_mass
#print axioms local_decay
#print axioms frequency
#print axioms first_order
end HiddenProductWord
