import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OneFlagEntropy

/-- q is the energy of the small block. The mixed energy is c.
The fourth power of the residual normalized gain is at most q+2*c. -/
theorem budget (q c v ε a : ℝ) (nonneg : 0 ≤ q) (total : q ≤ 2)
    (small : q ≤ 14*ε+8*a) (cross : c^2 ≤ 2*q) (res : v^4 ≤ q+2*c) :
    v^8 ≤ 252*ε+144*a := by
  have hq : q^2 ≤ 2*q := by nlinarith
  have mid : (q+2*c)^2 ≤ 18*q := by nlinarith [sq_nonneg (q-c)]
  have sq := mul_self_le_mul_self (show 0 ≤ v^4 by nlinarith [sq_nonneg (v^2)]) res
  linarith

/-- The mixed-block and last-band energy estimates, with u bounding
the square root of two, before conversion to a gain. -/
theorem split (q h l ε a u : ℝ) (eps : 0 ≤ ε) (cap : u ≤ 3/2)
    (high : h ≤ 2*u*ε) (low : l ≤ 4*ε+4*a) (combine : q ≤ 2*(h+l)) :
    q ≤ 14*ε+8*a := by
  nlinarith

/-- Exact tail inflation for projecting the tilted leading axis
against the entire spectrum without bands. -/
theorem tilted (s : ℝ) (hs : 0 < s) :
    s/4 + 1/2 + 1/(4*s) = (s+1)^2/(4*s) := by
  field_simp
  ring

#print axioms budget
#print axioms split
#print axioms tilted
end OneFlagEntropy
