import Std

/-! Integer certificates for the two-contact graph and the 20-child threshold map.
    Inputs to each marked interval step are in millionths. -/
namespace SilentPrismRotation

def flags (r : Fin 3) : Bool × Bool × Bool :=
  (decide (r=1),decide (r=1),decide (r=2))

theorem realize (x y z : Bool) : (x = y ∧ (x && z) = false) ↔
    ∃ r : Fin 3, flags r = (x,y,z) := by
  constructor
  · intro h
    refine ⟨if x then 1 else if z then 2 else 0, ?_⟩
    revert h
    cases x <;> cases y <;> cases z <;> decide
  · rintro ⟨r,h⟩
    have ha : ∀ t : Fin 3,
        (flags t).1 = (flags t).2.1 ∧ ((flags t).1 && (flags t).2.2) = false := by decide
    specialize ha r
    rw [h] at ha
    exact ha

theorem unique : ∀ a b : Fin 3, flags a = flags b → a = b := by decide

theorem silent : ∀ r : Fin 3, r = 0 ↔
    (flags r).1 = false ∧ (flags r).2.2 = false := by decide

-- Each occupied class injects into the vacant class. This is the lower
-- endpoint and its integral gap outside the isolated-edge case.
theorem endpoint (empty left right : Nat) (h : left ≤ empty) (k : right ≤ empty) :
    empty + left + right ≤ 3*empty ∧
    (left ≠ empty ∨ right ≠ empty → empty + left + right + 1 ≤ 3*empty) := by
  omega

-- In the graph before adding a missing edge, deleting its endpoints from an
-- independent set containing both gives injections into all other classes.
theorem joint (both left right empty : Nat)
    (h : both ≤ left) (k : both ≤ right) (g : both ≤ empty) :
    4*both ≤ both+left+right+empty := by omega

-- With x = 2^d, the interval half-width for one live flag is
-- (x-1)/(4(x+1)); for both live it is (x-1)/(3(x+2)).
theorem forced (x : Nat) (h : 2 ≤ x) :
    (x-1)*(3*(x+2)) ≤ (x-1)*(4*(x+1)) := by
  exact Nat.mul_le_mul_left _ (by omega)

theorem thirdVsFourth :
    4*(2^3-1) < 3*(2^3+2) ∧ 3*(2^4+2) < 4*(2^4-1) := by decide

def million : Nat := 1000000
def num (p : Nat) := (10*(million-p))^20
def den (p : Nat) := 9^21 * million^20 + num p

theorem center : 10 * num 100000 = den 100000 := by decide

-- Twice a lower bound for the derivative magnitude beats three. The
-- minimum numerator is at .105 and the maximum denominator is at .095.
theorem slope :
    2 * 20 * 10^20 * 895000^19 * million * 9^21 * million^20 >
      3 * den 95000 ^ 2 := by decide

def step (l h a b : Nat) : Bool :=
  decide (million * num h ≤ a * den h ∧ b * den l ≤ million * num l ∧
          a < l ∧ h < b)

theorem six :
    step 95000 105000 90410 110423 &&
    step 90410 110423 80899 120761 &&
    step 80899 120761 65133 144649 &&
    step 65133 144649 38610 192005 &&
    step 38610 192005 12693 293692 &&
    step 12693 293692 872 414474 = true := by decide

#print axioms realize
#print axioms unique
#print axioms silent
#print axioms endpoint
#print axioms joint
#print axioms forced
#print axioms thirdVsFourth
#print axioms center
#print axioms slope
#print axioms six
end SilentPrismRotation
