import Std

namespace PrismPartnerQueries

/-- A physical service bit and an assigned token with its correction.
The two possible wirings give one four-cycle of compatible complement equations. -/
def tag (a u x : Bool) := a ^^ u ^^ x

theorem cycle : ∀ a c u v x y : Bool,
    (tag a u x ^^ tag c u y ^^ tag a v x ^^ tag c v y) = false := by decide

/-- Fix the swap at the root column. Propagate past each switch in turn. -/
def last : Bool → List Bool → Bool
  | p, [] => p
  | p, a::l => last (p ^^ a) l

theorem winding (s : List Bool) (first : Bool) :
    last first s = (first ^^ last false s) := by
  induction s generalizing first with
  | nil => cases first <;> rfl
  | cons a s h =>
    simp only [last]
    rw [h (first ^^ a), h (false ^^ a)]
    cases first <;> cases a <;> cases last false s <;> rfl

/-- Clear denominators. If the early mass of one-answers agrees on the
two parity classes, only the probability of reaching the cutoff can pay the gap. -/
theorem late (p q quota allowance early hi lo budget : Nat)
    (up : p ≤ early + hi + quota + allowance)
    (down : early + lo ≤ q + quota + allowance)
    (cost : hi ≤ budget) :
    p ≤ q + 2*quota + 2*allowance + budget := by omega

/-- The common mass contributes the same ones on both inputs. When the
expensive branch runs, answer one only on the higher probability. -/
theorem lottery (p q quota allowance den : Nat)
    (large : q + 2*quota ≤ p) (h : allowance ≤ quota) (ok : p ≤ den) :
    let same := q + quota - allowance
    let rare := p + 2*allowance - q - 2*quota
    same + rare ≤ den ∧ same + allowance = q + quota ∧
    same + rare + quota = p + allowance := by omega

/-- Marker extremes, opposite shore contamination on both sides and both
thermal tails. The remaining margin strictly exceeds 148 millionths. -/
theorem margin :
    (60253-10232:Nat)*10*65536 > (500000+148)*65536+4*1000000 := by decide

#print axioms cycle
#print axioms winding
#print axioms late
#print axioms lottery
#print axioms margin

end PrismPartnerQueries
