import Mathlib.Tactic

namespace TranslatedActivationOrigin

variable {R : Type*} [CommRing R]

theorem star (r : R) (hr : r * r = r) : r * (1 - r) = 0 := by
  rw [mul_sub, mul_one, hr, sub_self]

theorem pair (h x y xy u v : R) (hh : h * h = h) :
    xy + u*y + v*x + u*v*h - (x+u*h)*(y+v*h) =
    xy - x*y + (1-h)*(u*y+v*x) := by
  linear_combination -u*v*hh

theorem triple (h x y z xy xz yz xyz u v w : R) (hh : h * h = h) :
    xyz + u*yz + v*xz + w*xy + u*v*z + u*w*y + v*w*x + u*v*w*h
      - (xy+u*y+v*x+u*v*h)*(z+w*h) =
    xyz - xy*z + u*(yz-y*z) + v*(xz-x*z)
       + (1-h)*(w*xy + u*w*y + v*w*x + u*v*z) := by
  linear_combination -u*v*w*hh

/-- The three sign parameters are the constants in the three affine
    factors of the forbidden-corner indicator. -/
def readout (a x y z xy xz yz xyz s t p : R) :=
  xyz + s*yz + t*xz + p*xy + s*t*z + s*p*y + t*p*x + s*t*p*a

set_option maxHeartbeats 900000 in
/-- Off the valid slice the error is exactly the change in the old
    constant coefficient times the difference of the two anchors. -/
theorem shifted (a h x y z xy xz yz xyz u v w s t p : R) :
    readout a (x+u*h) (y+v*h) (z+w*h)
      (xy+u*y+v*x+u*v*h) (xz+u*z+w*x+u*w*h) (yz+v*z+w*y+v*w*h)
      (xyz+u*yz+v*xz+w*xy+u*v*z+u*w*y+v*w*x+u*v*w*h)
      (s-u) (t-v) (p-w) =
    readout a x y z xy xz yz xyz s t p + ((s-u)*(t-v)*(p-w)-s*t*p)*(a-h) := by
  unfold readout
  ring

/-- The exact identity in the binary implementation. -/
theorem guarded [CharP R 2] (r x y z xy xz yz xyz u v w : R)
    (hh : (1+r)*(1+r) = 1+r) :
    xyz + u*yz + v*xz + w*xy + u*v*z + u*w*y + v*w*x + u*v*w*(1+r)
      + (xy+u*y+v*x+u*v*(1+r))*(z+w*(1+r)) =
    xyz + xy*z + u*(yz+y*z) + v*(xz+x*z)
       + r*(w*xy + u*w*y + v*w*x + u*v*z) := by
  have zero : (2:R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  linear_combination u*v*w*hh +
    (w*xy + u*w*y + v*w*x + u*v*z + u*v*w*(1+r))*zero

#print axioms star
#print axioms pair
#print axioms triple
#print axioms shifted
#print axioms guarded

end TranslatedActivationOrigin
