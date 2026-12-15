import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Numerical inequalities in the finite common-list argument. They do
not formalize the matrix identities or the existence of the good sign. -/
namespace AlternatingCornerGain

/-- Square norm after either sign. c is the real cross inner product
before multiplication by the chosen step length, b the squared step. -/
theorem contraction {u p z c b : ℝ} (hp : 0 ≤ p)
    (part : u+p=z) (cross : c ≤ 4*p) (step : b ≤ 16*p) :
    u+2*c/12+b/144 ≤ z := by
  linarith

/-- The geometric shrink for the singular-value update. -/
theorem boost {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    s+s*(1-s) ≤ s*(1+(1-s)/2)^2 ∧ s*(1+(1-s)/2)^2 ≤ 1 := by
  constructor
  · linarith [mul_nonneg lo (sq_nonneg (1-s))]
  · linarith [mul_nonneg (sq_nonneg (1-s)) (show 0 ≤ 4-s by linarith)]

/-- The absorption and clipping bounds in units of initial missing mass.
a is the intermediate slack. u is the unclipped and t the clipped RMS. -/
theorem gain {a tail loss u t bad : ℝ} (small : a ≤ 1/64)
    (survivor : tail ≤ 1/32) (leak : loss ≤ 1/16)
    (mass : 1-3*a-tail-loss ≤ u^2) (hu : 0 ≤ u)
    (clip : u ≤ t+7/16) (exceptional : bad ≤ 16/400) :
    1/1024 < (t^2-bad)/144 := by
  have hu' : 9/10 ≤ u := by
    by_contra! hl
    linarith [mul_lt_mul_of_pos_right hl (show 0 < u+9/10 by linarith)]
  have ht : 37/80 ≤ t := by linarith
  linarith [mul_nonneg (show 0 ≤ t-37/80 by linarith)
                        (show 0 ≤ t+37/80 by linarith)]

end AlternatingCornerGain
#print axioms AlternatingCornerGain.contraction
#print axioms AlternatingCornerGain.boost
#print axioms AlternatingCornerGain.gain
