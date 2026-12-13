import Std

/-!
The seven Booleans are the diagonal masses, over the binary field, of
001,010,011,100,101,110,111 in *literal* order. A forbidden 000 has
vanishing first and second moments. Its only signed imitation on those
seven records needs every record. Even a single missing record suffices.

The integer part takes necessary inequalities for a hypothetical shifted
positive semidefinite matrix after clearing denominators. These lemmas do
not formalize the extraction of the inequalities or the input clauses.
-/

namespace MissingCubicShift

theorem allSeven (a b c d e f g : Bool)
    (mass : (a ^^ b ^^ c ^^ d ^^ e ^^ f ^^ g) = true)
    (first : (d ^^ e ^^ f ^^ g) = false)
    (second : (b ^^ c ^^ f ^^ g) = false)
    (third : (a ^^ c ^^ e ^^ g) = false)
    (both12 : (f ^^ g) = false)
    (both13 : (e ^^ g) = false)
    (both23 : (c ^^ g) = false) :
    a && b && c && d && e && f && g = true := by
  decide +revert

-- Keep both zero-tag contributions summed through both implications.
theorem port (u g p q z d e x y f bad a b : Int)
    (left : -2*u + a + 2*p ≥ 0)
    (right : -2*u + a + 2*q ≥ 0)
    (tags : 4*u + b - 3*(p+q) + 2*z ≥ 0)
    (diff : d+e + 2*g - 2*z ≥ 0)
    (first : x-d + 2*g ≥ 0) (second : y-e + 2*g ≥ 0)
    (both : 4*u + 6*g - 3*(x+y) + 2*f ≥ 0)
    (imp : u-bad-f + 2*g ≥ 0) :
    2*bad ≤ 28*g + 9*a + 3*b := by omega

theorem switches (u g a b x y f h s t : Int)
    (port2 : 2*a ≤ 28*g + 9*(8*g) + 3*(12*g))
    (port3 : 2*b ≤ 28*g + 9*(10*g) + 3*(22*g))
    (real2 : u-a ≤ x) (real3 : u-2*b ≤ y)
    (shift2 : f ≤ a+2*g) (shift3 : h ≤ b+2*g)
    (norm2 : u+3*g+2*f-s-x ≥ 0)
    (norm3 : u+3*g+2*h-t-y ≥ 0)
    (sum : s+t=u) : u ≤ 586*g := by omega

end MissingCubicShift

#print axioms MissingCubicShift.allSeven
#print axioms MissingCubicShift.port
#print axioms MissingCubicShift.switches
