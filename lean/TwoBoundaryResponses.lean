import Std

namespace TwoBoundaryResponses

abbrev F := Fin 3

-- For insertion of six backward equations, keep the running prefix sum
-- and the contribution of the exterior part of the next window.
def step (u : F) (p : F × F) : F × F := (p.1 + (p.1+p.2), p.2-u)

theorem insertSix : ∀ u x b : F, let f := step u
    f (f (f (f (f (f (x,b)))))) = (x,b) := by decide

-- The outer equations can be tested on four projective functionals.
def dot (a b x y : F) := a*x+b*y

theorem project : ∀ x y u v : F, x*v-y*u ≠ 0 →
    let good := fun (a b : F) => dot a b x y = 0 ∧ dot a b u v ≠ 0
    good 1 0 ∨ good 1 1 ∨ good 1 2 ∨ good 0 1 := by
  decide

-- One residual is already known to vanish. If the new left response
-- lies off the comparison line, the right column can be chosen next.
theorem chooseLeft : ∀ x y u v a b : F, dot a b x y = 0 →
    dot a b u v ≠ 0 → (x ≠ 0 ∨ y ≠ 0) → x*v-y*u ≠ 0 := by decide

-- The two exterior errors on one side in order of propagation.
theorem twoFlips : ∀ xi xj t q r p a : F,
    q ≠ 0 → r ≠ 0 → p ≠ 0 →
    q*xj = 0 → a*xj+r*xi = 0 → (xj=0 → p*t+xi = 0) →
    xi = 0 ∧ xj = 0 ∧ t = 0 := by decide

-- On the middle two-dimensional solution space the determinant vanishes
-- exactly at a collision of two finite signatures.
def det (x y : F × F) := x.1*y.2-x.2*y.1

set_option maxHeartbeats 6000000

theorem collision : ∀ a b c d e f g h : F,
    let z := (a-c,b-d)
    det (a+e+g,b+f+h) (c+e+g,d+f+h) = 0 ↔
    det z (e,f) + det z (g,h) = 0 - det z (a,b) := by decide

#print axioms insertSix
#print axioms project
#print axioms chooseLeft
#print axioms twoFlips
#print axioms collision
end TwoBoundaryResponses
