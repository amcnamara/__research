import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TwoLateSignCosts

/-- Input a, terminal h and query Gram entries q before and r after.
t distinguishes common (1) from opposite (0) signs, c is the product
of the two history multipliers. w is the auxiliary overlap. -/
theorem tagged {R : Type*} [CommRing R] (a h q r t c w : R)
    (history : a - h = q - r)
    (signs : t = 1 ∨ (t = 0 ∧ c = 1 ∧ w = h)) :
    a + t*w + c*(r + t*q) = t*a + w + c*(q + t*r) := by
  rcases signs with rfl | ⟨rfl, rfl, rfl⟩
  · ring
  · have ha := sub_eq_iff_eq_add.mp history
    rw [ha]
    ring

/-- The two output subspaces acquire reciprocal factors on opposite signs. -/
theorem reciprocal {R : Type*} [CommRing R] (b d u v : R) (h : b*d = 1) :
    b*d*u+d*b*v = u+v := by
  rw [mul_comm d b, h]
  ring

/-- Missing the supplied auxiliary registers costs less than the allowed
squared norm at the indicated information threshold. -/
theorem blank (p g : ℝ) (hp : p ≤ (1:ℝ)/2^22) (hg : g ≤ (1:ℝ)/2^23) :
    1/1024 + 1024*p + 2*33*256*g < 1/256 := by
  linarith

/-- Moment cost for the fixed tilt and cap, in nats per site. -/
theorem moment (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 4/7) :
    3/8 - (z^2/2+z/16) > (7:ℝ)/10/4 := by
  nlinarith

/-- No independence of different line memories after averaging is required. -/
theorem transfer (k r n i b : ℝ) (hr : 0 < r) (hn : 0 < n) (hi : 0 ≤ i)
    (hk : k*b ≤ 33) (hb : 0 ≤ b) (h : n*r/4 ≤ n*k*i) :
    b/132 ≤ i/r := by
  have h₁ : r/4 ≤ k*i := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h]
  apply (le_div_iff₀ hr).mpr
  linarith only [mul_le_mul_of_nonneg_right h₁ hb, mul_le_mul_of_nonneg_right hk hi]

#print axioms tagged
#print axioms reciprocal
#print axioms blank
#print axioms moment
#print axioms transfer
end TwoLateSignCosts
