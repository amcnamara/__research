import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Normalized binary sampling without replacement, consecutive moments x,y,z.
Here a = j/n. For a large mean the sign of the population has been
chosen so its mean b is positive. No new independence is assumed. -/
namespace VisibleHit

/-- One step preserves the ratio bound and charges the loss to j/n. -/
theorem step {a b x y z : ℚ}
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < b) (hb' : b ≤ 1)
    (small : 4 * a ≤ b * b) (hx : 0 ≤ x)
    (hlo : b * x ≤ 2 * y) (hhi : y ≤ b * x)
    (rec : (1 - a) * z = b * y - a * x) :
    b * y ≤ 2 * z ∧ z ≤ b * y ∧ b * (b * y - z) ≤ 2 * a * y := by
  have hx' := mul_nonneg hb.le hx
  have hy : 0 ≤ y := by linarith only [hx', hlo]
  have hyx : b * y ≤ x := by
    have h := mul_le_of_le_one_left hy hb'
    exact h.trans (hhi.trans (mul_le_of_le_one_left hx hb'))
  have low : b * b * y ≤ 2 * b * (1 - a) * z := by
    linarith only [mul_le_mul_of_nonneg_left hlo ha,
      mul_le_mul_of_nonneg_right small hy, congrArg (fun v : ℚ => b * v) rec]
  have hz : 0 ≤ z := nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg (mul_nonneg hb.le hb.le) hy) low)
    (mul_pos (by linarith : (0:ℚ) < 2 * b) (sub_pos.mpr ha'))
  have lo : b * y ≤ 2 * z := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [low, mul_nonneg (mul_nonneg hb.le ha) hz]
  have hi : z ≤ b * y := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha')
    linarith only [rec, mul_le_mul_of_nonneg_left hyx ha]
  refine ⟨lo,hi,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hlo ha,
    congrArg (fun v : ℚ => b * v) rec, mul_nonneg (mul_nonneg hb.le ha) hz]

/-- The small-mean induction. Bound x by w and y by w/16. -/
theorem central {a b x y z w : ℚ} (ha : 0 ≤ a) (ha' : 1024 * a ≤ 1)
    (hb : |b| ≤ 1/32) (hw : 0 ≤ w) (hx : |x| ≤ w) (hy : |y| ≤ w/16)
    (rec : (1 - a) * z = b * y - a * x) : |z| ≤ w/256 := by
  have p : 0 < 1 - a := by linarith only [ha']
  have d : |(1-a)*z| ≤ |b*y| + |a*x| := by
    rw [rec]
    exact abs_sub _ _
  rw [abs_mul, abs_of_pos p, abs_mul, abs_mul, abs_of_nonneg ha] at d
  apply le_of_mul_le_mul_left _ p
  linarith only [d, mul_le_mul_of_nonneg_right hb (abs_nonneg y),
    mul_le_mul_of_nonneg_left hx ha, hy, hw,
    mul_le_mul_of_nonneg_right ha' hw]

#print axioms VisibleHit.step
#print axioms VisibleHit.central

end VisibleHit
