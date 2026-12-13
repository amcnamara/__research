import Std

namespace ActivatedPrismPath

-- A self-opposite vertex cannot be selected. Both continuations conflict with it.
theorem blocked (x y z : Nat) (step : x≤y+z) (left : x+y≤1) (right : x+z≤1) :
    x=0 := by omega

-- In a receiving triangle the two self-opposite flags must stay off.
-- The incoming filler d is then forced off, leaving the optional predecessor x.
theorem filler (d x y z : Nat) (hy : y≤x+z) (hz : z≤x+y)
    (pack : x+y+z≤1) (incoming : d≤y+z) : y=0 ∧ z=0 ∧ d=0 := by
  have by₁ := blocked y x z hy (by omega) (by omega)
  have bz := blocked z x y hz (by omega) (by omega)
  omega

-- Starting from the active entrance, the selected arm reaches its exit.
-- A second partial suffix would reach the other exit, which is forbidden.
theorem fork (x y a b z : Nat) (entrance : x+y=1) (exit : a+b≤1)
    (first : x≤a) (second : y≤b) (outA : a≤z) (outB : b≤z) (bit : z≤1) :
    x=a ∧ y=b ∧ a+b=1 ∧ z=1 := by omega

-- If the clause has at least one true position, exactly one of the four
-- paths is compatible with the assignment. The fourth demands a and not a.
def choices (a b c : Bool) :=
  [a,!a && b,!a && !b && c,a && !a].count true

theorem firstTrue (a b c : Bool) : choices a b c = (a || b || c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

-- Each real active flag covers two different target slots. One is used
-- by its predecessor. Every active join uses one additional slot.
theorem price (n m p covered reserved extras : Nat)
    (hc : covered = 2*(p+3*n+17*m))
    (hr : reserved = p+3*n+17*m+(n+2*m))
    (h : reserved+extras=covered) : extras=p+2*n+15*m := by omega

#print axioms blocked
#print axioms filler
#print axioms fork
#print axioms firstTrue
#print axioms price

end ActivatedPrismPath
