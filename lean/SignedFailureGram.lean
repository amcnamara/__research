import Mathlib

/-! The five possible target reports while the six raw controls are hidden.
The forms are scaled by 768. Add the inequality on each real and imaginary
component to allow arbitrary work vectors. -/
namespace SignedFailureGram

def loss (e x y z h : ℝ) :=
  3 * (9*(h-e)^2 + 9*(x-e)^2 + 9*(y-e)^2 + 3*(z-e)^2 +
    3*(x-h)^2 + 3*(y-h)^2 + (z-h)^2)

def charge (e x y z h : ℝ) :=
  171*e^2 + 57*x^2 + 57*y^2 + 19*z^2 + 57*h^2

theorem identity (e x y z h : ℝ) :
    charge e x y z h - loss e x y z h =
      (9*e + 3*x + 3*y + z + 3*h)^2 +
        9*(x-y)^2 + 3*(x-z)^2 + 3*(y-z)^2 := by
  unfold loss charge
  ring

theorem domination (e x y z h : ℝ) :
    loss e x y z h ≤ charge e x y z h := by
  rw [← sub_nonneg, identity]
  positivity

theorem attains (x y : ℝ) (unit : x^2 + y^2 = 1)
    (realPart : 126*x = -121) :
    ((-(9+7*x)/3)^2 + (-7*y/3)^2 = 1) ∧
    loss 1 x x x (-(9+7*x)/3) + loss 0 y y y (-7*y/3) = 361 := by
  unfold loss
  constructor <;> nlinarith

theorem average :
    (3/4:ℝ)*(361/768) + (1/4)*(37/64) = 509/1024 := by norm_num

#print axioms identity
#print axioms domination
#print axioms attains
#print axioms average
end SignedFailureGram
