import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace TwoDirectionsAtEveryPrefix

/-- Average losses at two complementary ranks. Prices use half the receiver
information. The directional hypotheses compare the same physical prefix. -/
theorem balanced {x y u v m w s : ℝ} (hs : 0 ≤ s)
    (hx : x - m / 2 ≤ 2 * u + s) (hy : y - m / 2 ≤ 2 * v + s)
    (cx : 4 * x / 5 ≤ 2 * u + s) (cy : 4 * y / 5 ≤ 2 * v + s)
    (hm : m ≤ (x + y) / 5) (hw : 2 * (u + v) ≤ w + s)
    (h : 2 * w ≤ 9 * (x + y) / 5 - m) :
    |u - v| ≤ 16 * s ∧ |x - 5 * (u + v) / 4| ≤ 18 * s ∧
    |y - 5 * (u + v) / 4| ≤ 18 * s ∧ (x + y) / 5 - m ≤ 6 * s := by
  have a : (x + y) / 5 - m ≤ 6 * s := by linarith
  have b : 2 * (u + v) ≤ 4 * (x + y) / 5 + 4 * s := by linarith
  have c : x - y ≤ 30 * s := by linarith only [hx, cy, hw, h]
  have d : y - x ≤ 30 * s := by linarith only [hy, cx, hw, h]
  simp only [abs_le]
  repeat' constructor
  all_goals linarith

/-- If the two Holevo terms are available in the actual receivers,
their sum is at most the full information paid. -/
theorem visible {q w p E : ℝ} (hq : p ≤ 2 * q) (hp : w ≤ 9 * p / 10)
    (ht : 2 * q ≤ w + 2 * E) : q ≤ 10 * E ∧ w ≤ 18 * E := by
  constructor <;> linarith

#print axioms balanced
#print axioms visible
end TwoDirectionsAtEveryPrefix
