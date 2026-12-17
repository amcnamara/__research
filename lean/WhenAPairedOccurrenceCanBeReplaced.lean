import Mathlib.Tactic.Ring

/-! Four ordered vectors at a measured occurrence. Testing against
coefficient contexts constrains the six alternating coordinates.
A decomposable replacement must satisfy the relation below. -/

namespace PairedOccurrence
variable {R : Type*} [CommRing R]

def pf (a b c d e f : R) := a*f - b*e + c*d

theorem pair (x y z w a b c d : R) :
    pf (x*b-y*a) (x*c-z*a) (x*d-w*a) (y*c-z*b) (y*d-w*b) (z*d-w*c) = 0 := by
  unfold pf
  ring

theorem line (a b c d e f t : R) :
    pf (1+t*a) (t*b) (t*c) (t*d) (t*e) (1+t*f)
      = 1 + t*(a+f) + t^2 * pf a b c d e f := by
  unfold pf
  ring

theorem refuses [Nontrivial R] (a b c d e f : R)
    (sum : a + f = 0) (quad : pf a b c d e f = 0) (t : R) :
    pf (1+t*a) (t*b) (t*c) (t*d) (t*e) (1+t*f) ≠ 0 := by
  rw [line,sum,quad,mul_zero,mul_zero,add_zero,add_zero]
  exact one_ne_zero

theorem scaling (a b c d e f t u : R) (unit : t*u = 1) :
    pf a (t*b) c d (u*e) f = pf a b c d e f := by
  unfold pf
  rw [show t*b*(u*e) = b*e by calc
    _ = t*u*(b*e) := by ring
    _ = _ := by rw [unit,one_mul]]

#print axioms pair
#print axioms refuses
#print axioms scaling
end PairedOccurrence
