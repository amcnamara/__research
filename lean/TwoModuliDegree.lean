import Mathlib.Tactic

namespace TwoModuliDegree

set_option maxHeartbeats 1600000 in
theorem fourTermDet {R : Type*} [CommRing R] [CharP R 2] (a b c d : R) :
let u := a+b+c+d
let v := a^3+b^3+c^3+d^3
let w := a^5+b^5+c^5+d^5
(v + u^3)*v + u*(w+u^5) = (a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d) := by
  have zero : (2:R) = 0 := by
    simpa using (CharP.cast_eq_zero R 2)
  let u := a+b+c+d
  let h := a*b + a*c + a*d + b*c + b*d + c*d
  let j := a*b*c + a*b*d + a*c*d + b*c*d
  let k := a*b*c*d
  let delta := 2*u^6 - 7*u^4*h + 7*u^3*j + 7*u^2*h^2
    - 2*u^2*k - 12*u*h*j + 5*j^2
  dsimp only
  calc
    _ = (a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d)+2*delta := by
      dsimp only [delta, u, h, j, k]
      ring
    _ = _ := by rw [zero, zero_mul, add_zero]

theorem ninthLinear {R : Type*} [CommRing R] (x t A B C h j y z : R) :
  x^9 + (A+h*t)*t + (B+x*h*t)*y^2 + (C+j*t)*z =
  x^9 + B*y^2 + C*z + (A+x*h*y^2+j*z)*t + h*t^2 := by
  ring

end TwoModuliDegree
