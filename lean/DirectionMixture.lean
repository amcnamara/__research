import Mathlib.Tactic.NoncommRing

namespace DirectionMixture

-- u and v are the two arc coefficients on the right.
-- w and x denote the adjoints on the left, avoiding any commutation.
theorem arcs {R : Type*} [Ring R] (u v w x A D S : R)
    (circle : D*D + S*S = 1) :
    (w*A*u + w*(A*D)*v + x*(D*A)*u + x*A*v)
      - ((w+x*D)*A*(u+D*v) + x*S*A*(S*v)) =
    x*((A*D-D*A)*D + (A*S-S*A)*S)*v := by
  have h : x*A*(D*D+S*S)*v = x*A*v := by rw [circle, mul_one]
  calc
    _ = x*((A*D-D*A)*D + (A*S-S*A)*S)*v +
        x*A*v - x*A*(D*D+S*S)*v := by noncomm_ring
    _ = _ := by rw [h, add_sub_cancel_right]

-- For application, p and q include opposite imaginary units on
-- opposite sides. Their middle product is the sine contribution.
theorem signs {R : Type*} [Ring R] (p q r s A : R) :
    (p+r)*A*(q+s) + (p-r)*A*(q-s) = 2*(p*A*q + r*A*s) := by
  noncomm_ring

#print axioms arcs
#print axioms signs
end DirectionMixture
