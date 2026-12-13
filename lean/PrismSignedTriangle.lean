import Std

namespace PrismSignedTriangle

/-- The three singleton connector masks and the full connector mask. -/
inductive State where
  | a | b | c | full
  deriving DecidableEq, Repr

open State

def mask : State → BitVec 3
  | a => 1
  | b => 2
  | c => 4
  | full => 7

/-- Subdivide the two legs missing from the chosen singleton pivot. -/
def turn : State → State → State
  | full, s => s
  | a, a | b, b | c, c => full
  | a, full | b, c | c, b => a
  | b, full | c, a | a, c => b
  | c, full | a, b | b, a => c

theorem flips (pivot s : State) :
    mask (turn pivot s) = (mask s ^^^ (7 ^^^ mask pivot)) := by
  cases pivot <;> cases s <;> decide

theorem involution (pivot s : State) : turn pivot (turn pivot s) = s := by
  cases pivot <;> cases s <;> rfl

/-- Inside the triangle, a singleton consumes one leg and the opposite edge.
    All three occupied legs leave no internal edge. -/
def triangle (p : Int) (bc ac ab : Int) : State → Int
  | a => p * bc
  | b => p * ac
  | c => p * ab
  | full => p * p * p

def weight (w : State → Int) (pivot s : State) : Int :=
  let p := w pivot
  triangle p (p*w (turn pivot a)) (p*w (turn pivot b))
      (p*w (turn pivot c)) (turn pivot s)

theorem same_scale (w : State → Int) (pivot s : State) :
    weight w pivot s = w pivot * w pivot * w s := by
  cases pivot <;> cases s <;> simp only [weight, triangle, turn, Int.mul_assoc]

theorem usable (w : State → Int) (pivot : State) (nz : w pivot ≠ 0) :
    w pivot * w pivot ≠ 0 ∧ ∀ s, weight w pivot s = w pivot * w pivot * w s := by
  exact ⟨Int.mul_ne_zero nz nz, same_scale w pivot⟩

#print axioms flips
#print axioms usable

end PrismSignedTriangle
