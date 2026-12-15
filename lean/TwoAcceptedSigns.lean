import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Root masses of correct and incorrect accepted replies.
The approximating replies have no required total mass. -/
namespace TwoAcceptedSigns

theorem angular {a b c d p β γ : ℝ}
    (mass : a^2+b^2=p) (score : a^2-b^2=p*β)
    (other : c^2-d^2≤p*γ) (hγ : 0≤γ) (ord : γ≤β) (hβ : β≤1) :
    p*(1-Real.sqrt (1-(β-γ)^2))/2 ≤ (a-c)^2+(b-d)^2 := by
  let g := β-γ
  have hg : 0≤g := sub_nonneg.mpr ord
  have hg1 : g≤1 := by dsimp [g]; linarith
  have hp : 0≤p := by rw [← mass]; positivity
  rcases eq_or_lt_of_le hg1 with h | h
  · have bg : γ=0 := by dsimp [g] at h; linarith
    have one : β=1 := by dsimp [g] at h; linarith
    rw [one, mul_one] at score
    rw [bg, mul_zero] at other
    have hb : b=0 := by nlinarith [mass,score]
    rw [hb] at mass
    rw [one,bg,hb]
    norm_num
    nlinarith only [mass, other, sq_nonneg (a-2*c)]
  let r := Real.sqrt (1-g^2)
  let w := 1+r
  have positive : 0<1-g^2 := by nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr positive
  have square : r^2 = 1-g^2 := Real.sq_sqrt positive.le
  have hw : 0<w := by dsimp [w]; positivity
  have large : 0<w-g := by dsimp [w]; linarith
  have gap : 0<w^2-g^2 := by nlinarith [mul_pos large (show 0<w+g by positivity)]
  change p*(1-r)/2 ≤ _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos gap hw)
  have eq : (w^2-g^2)*w*(1-r)/2=w*g^2*(w-1) := by
    dsimp [w]
    rw [show g^2=1-r^2 by linarith only [square]]
    ring
  have identity :
      ((a-c)^2+(b-d)^2-p*(1-r)/2)*((w^2-g^2)*w) =
      (w-g)*((w+g)*c-w*a)^2+(w+g)*((w-g)*d-w*b)^2+
      g*(w^2-g^2)*(p*γ-(c^2-d^2))+p*g^3*γ := by
    have delta : p*g=a^2-b^2-p*γ := by dsimp [g]; rw [mul_sub,score]
    linear_combination -p * eq - w^2*g * delta - w*g^2 * mass
  rw [identity]
  have diff := sub_nonneg.mpr other
  positivity

theorem quadratic {a b c d p β γ : ℝ}
    (mass : a^2+b^2=p) (score : a^2-b^2=p*β)
    (other : c^2-d^2≤p*γ) (hγ : 0≤γ) (ord : γ≤β) (hβ : β≤1) :
    p*(β-γ)^2/4 ≤ (a-c)^2+(b-d)^2 := by
  apply le_trans _ (angular mass score other hγ ord hβ)
  have hp : 0≤p := by rw [← mass]; positivity
  have h : 0≤1-(β-γ)^2 := by nlinarith [show β-γ≤1 by linarith]
  have u : (β-γ)^2≤2*(1-Real.sqrt (1-(β-γ)^2)) := by
    nlinarith only [Real.sq_sqrt h, sq_nonneg (1-Real.sqrt (1-(β-γ)^2))]
  linarith only [mul_le_mul_of_nonneg_left u hp]

end TwoAcceptedSigns
#print axioms TwoAcceptedSigns.angular
#print axioms TwoAcceptedSigns.quadratic
