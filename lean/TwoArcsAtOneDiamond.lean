import Std

namespace TwoArcsAtOneDiamond

abbrev F := Fin 3

def ok (x y z t : F) : Bool :=
  x+y == z+t && (x == y || z == t)

def fits (x y z w u v a b c d e : F) : Bool :=
  ok x y a b && ok z a c d && ok b c e w && ok d e u v

set_option maxHeartbeats 4000000

theorem sectionFits : ∀ x y z w u v : F,
    x+y+z=0 → w+u+v=0 →
    fits x y z w u v z z (0-z-w) w w = true := by decide

theorem pulse : fits 0 0 0 0 0 0 1 2 2 2 1 = true := by decide

theorem separate : ∀ z w : F, z ≠ w →
    z ≠ 0-z-w ∧ w ≠ 0-z-w := by decide

-- If a connected component is nonsingleton its six boundary edges
-- give strictness, otherwise an incidence entry gives it.
theorem twoExtra (d k l r gain m : Nat)
    (even : d % 2 = 0)
    (basic : 4*(k+l) ≤ 2*d)
    (strict : 4*(k+l) < 2*d ∨ 1 ≤ r)
    (count : gain + k + l = m + 1 + d / 2 + r) :
    m + 2 ≤ gain := by omega

theorem afterDeletingVertex (a b cut : Nat)
    (incidence : a+b=4)
    (first : 4 ≤ a+cut)
    (second : 4 ≤ b+cut)
    (large : 6 ≤ a+cut ∨ 6 ≤ b+cut) :
    3 ≤ cut := by omega

#print axioms sectionFits
#print axioms pulse
#print axioms separate
#print axioms twoExtra
#print axioms afterDeletingVertex

end TwoArcsAtOneDiamond
