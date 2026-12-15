import Mathlib.Tactic

namespace TwoActiveFrames

private theorem powerBound {a : ℝ} (h : |a| ≤ 1) : 0 ≤ 1-a^4 := by
  have h4 := pow_le_pow_left₀ (abs_nonneg a) h 4
  rw [one_pow, show |a|^4 = a^4 by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]] at h4
  exact sub_nonneg.mpr h4

private theorem pair {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a^2-b^2)^2 ≤ (1-(a*b)^2)^2 := by
  linarith only [mul_nonneg (powerBound ha) (powerBound hb)]

private theorem interval {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    -1 ≤ a*b ∧ a*b ≤ 1 := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg b) (by norm_num)).trans (by norm_num)

/-- Half differences of the two squared row lengths of a relative
    determinant-one frame and its inverse. -/
theorem twoFrames {a b c d : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (det : a*d-b*c=1) :
    ((a^2+b^2-c^2-d^2)/2)^2 + ((d^2+b^2-c^2-a^2)/2)^2 ≤ 9/16 := by
  have hlow := (interval hb hc).1
  have hhigh := (interval ha hd).2
  have hu : 0 ≤ a*d := by linarith
  have hv : 0 ≤ -(b*c) := by linarith
  have hs : a*d + -(b*c) = 1 := by linarith
  have aux : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      (1-u^2)^2 + (1-v^2)^2 ≤ 9/8 := by
    intro u v h k sum
    have prod : u*v ≤ 1/4 := by nlinarith [sq_nonneg (u-v)]
    have z : (u*v)^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg h k) prod 2
    have id : v = 1-u := by linarith
    rw [id] at z ⊢
    linarith only [z]
  linarith only [aux _ _ hu hv hs, pair ha hd, pair hb hc]

/-- Three ordered contact masses normalized to sum to one. -/
theorem supportThree {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbc : c ≤ b) (hs : a+b+c = 1) :
    a*b*(1-b)+c*(1-c)^2 ≤ 64/243 := by
  have h : 0 ≤ 1-c := by linarith
  have p : a*b ≤ (1-c)^2/4 := by
    rw [show 1-c=a+b by linarith]
    nlinarith [sq_nonneg (a-b)]
  have k : 0 ≤ 13-9*c := by linarith
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left hbc (1:ℝ)) (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right p h, mul_nonneg (sq_nonneg (9*c-1)) k]

end TwoActiveFrames

#print axioms TwoActiveFrames.twoFrames
#print axioms TwoActiveFrames.supportThree
