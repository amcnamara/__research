import Mathlib.Tactic

namespace TraceOnTwoQuestions
open Finset

/-- A lower bound for all off-target price pairs from the separation of the sum
    of two phases.  Here s denotes the modulus of the sum and c the half-chord. -/
theorem separated (s c a b : ℝ) (hs : 3/10 ≤ s) (hc : s^2 + 4*c^2 = 4)
    (ha : 989/1000 ≤ a) (hb : 989/1000 ≤ b) :
    c^2 ≤ a*b ∧ 2*c ≤ a+b := by
  have h : c^2 ≤ 391/400 := by nlinarith
  constructor
  · nlinarith only [ha,hb,h, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · nlinarith only [ha,hb,h,sq_nonneg (c-989/1000)]

/-- The two control powers recover the same normalized real trace. -/
theorem recover (s c x u v : ℝ) (hs : 0 < s) (hr : c^2+s^2=1)
    (mean : 2*u^2=1+c^2-s^2*x) (twice : v=c^2-s^2*x) :
    (1-(2*u^2-1))/s^2-1=x ∧ (1-v)/s^2-1=x := by
  constructor <;> apply sub_eq_iff_eq_add.mpr <;>
    apply (div_eq_iff (pow_ne_zero 2 hs.ne')).mpr <;> nlinarith

/-- A common exact cost for all permutations containing just the two block types.
    Nonnegative symmetric weights on the three kinds of tight edges. -/
theorem mixture (b p : ℝ) (hb : b^2=3/4) (hpos : 0 < b)
    (hp : 1/2 ≤ p) (hq : p ≤ 1) :
    let A := (4-p)/8
    let B := (4-3*p)/8
    let C := p/4
    let h := (A*b-B/b)/2
    0 ≤ h ∧ h ≤ C*b ∧ 2*(B/b+2*h+(C*b-h))= (1-B)*b+B/b := by
  dsimp
  have inv : 1/b = 4*b/3 := by
    apply (div_eq_iff hpos.ne').mpr
    nlinarith
  have hb' : (4-3*p)/8/b=(4-3*p)/8*(4*b/3) := by
    rw [← inv, ← div_eq_mul_one_div]
  rw [hb']
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hp hpos.le,hpos]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hp hpos.le,mul_le_mul_of_nonneg_right hq hpos.le,hpos]
  · ring

/-- Exact discrete second moment of the nonnegative fourfold kernel. -/
theorem kernel (r : ℝ) (hr : 0 < r) :
    (2*r) / ((2*r^3+r)/3) ≤ 3/r^2 := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- Cost of assigning a perturbed third-root cluster a product price. -/
theorem clusters (x y a b c : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hc : c^2 ≤ a*b+x^2+y^2) :
    c^2 ≤ (a+2*x^2)*(b+2*y^2) := by
  nlinarith only [hc, mul_le_mul_of_nonneg_right ha (sq_nonneg y),
    mul_le_mul_of_nonneg_right hb (sq_nonneg x), sq_nonneg (x*y)]

/-- Adding just one node to a central difference converts an alternating
    first moment into a decreasing odd-denominator sum. -/
theorem extra (j a : ℝ) (h : 1 ≤ j) :
    (j-1/2)*(2*a/(4*j^2-1))=a/(2*j+1) := by
  have x : 4*j^2-1 ≠ 0 := by nlinarith
  have y : 2*j+1 ≠ 0 := by linarith
  field_simp
  ring

end TraceOnTwoQuestions
