import Std

/-!
For a reduced ternary block the seven indicator masses are in order
001,010,011,100,101,110,111 on literal signs. The last two literals
have zero pair rows. Additionally the last literal is physically pinned
false. Without that hypothesis every satisfying mass could be one.
No nonnegativity or probabilistic interpretation over F₂ is required.

The real inequalities are cleared to common denominator u. Only the
integer implications of the listed squared-norm tests are checked here.
-/

namespace CubicChargePairTrials

def fake (u v w x y z t : Bool) : Bool :=
  (u ^^ v ^^ w ^^ x ^^ y ^^ z ^^ t) &&
  !(v ^^ w ^^ z ^^ t) && !(u ^^ w ^^ y ^^ t) &&
  !(w ^^ t) && !(z ^^ t) && !(y ^^ t) && !(x ^^ y ^^ z ^^ t)

theorem unpinned : fake true true true true true true true = true := rfl

theorem ternaryForced (u v w x y z t : Bool)
    (physical : u = false ∧ w = false ∧ y = false ∧ t = false)
    (mass : (u ^^ v ^^ w ^^ x ^^ y ^^ z ^^ t) = true)
    (second : (v ^^ w ^^ z ^^ t) = false)
    (third : (u ^^ w ^^ y ^^ t) = false)
    (both : (w ^^ t) = false)
    (firstSecond : (z ^^ t) = false)
    (firstThird : (y ^^ t) = false) :
    (x ^^ y ^^ z ^^ t) = true := by
  decide +revert

-- d and e are the sums of tag marginals on the two vertices. z is
-- the sole remaining cross term. a,b are the two zero tags.
theorem exterior (u g d e z a b x : Int)
    (l : -2*u + 10*g + 2*d ≥ 0)
    (r : -2*u + 10*g + 2*e ≥ 0)
    (sum : 4*u+22*g-3*(d+e)+2*z ≥ 0)
    (diff : a+b+2*g-2*z ≥ 0)
    (cap : u+2*g-b ≥ 0)
    (imp : x-a+2*g ≥ 0) :
    u-58*g ≤ x := by omega

-- a,b are high exterior diagonals. The tag f forces the false label of bad.
theorem badPort (u g a b f bad : Int)
    (l : u-58*g ≤ a) (r : u-58*g ≤ b)
    (norm : 4*u+6*g-3*(a+b)+2*f ≥ 0)
    (imp : (u-bad)-f+2*g ≥ 0) :
    bad ≤ 179*g := by omega

-- s and x imply the active shift tag h, which forces the bad shifted port y.
theorem lowSwitch (u g x y h s : Int)
    (realZero : u-358*g ≤ x) (bad : y ≤ 179*g)
    (imp : y-h+2*g ≥ 0) (norm : u+3*g+2*h-s-x ≥ 0) :
    s ≤ 723*g := by omega

theorem incompatible (u g s t : Int)
    (small : 1446*g < u) (total : s+t=u)
    (first : s ≤ 723*g) (second : t ≤ 723*g) : False := by omega

#print axioms unpinned
#print axioms ternaryForced
#print axioms exterior
#print axioms badPort
#print axioms lowSwitch
#print axioms incompatible

end CubicChargePairTrials
