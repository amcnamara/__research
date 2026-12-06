import Std.Tactic.BVDecide

/-! The compact four-triple lower bound from the signed partial-bank prices.
Each Boolean edge flag records zero loss. A vertex gets its role and level
from any incident zero-loss edge. Untouched vertices can use arbitrary
labels. The equality argument even allows a fourth level at this purely
graph-theoretic step. All six edge prices sum to at most 12. -/
namespace FourEvenTriplesWeakFaults

abbrev Level := Bool × Bool
abbrev Cost := BitVec 4

def valid (good r s : Bool) (c d : Level) : Bool :=
  !good || ((r != s) && ((c.1 == d.1) && (c.2 == d.2)))

/-- Two paid orbits when both anchors exist and equality of the roles agrees
with equality of the levels. Every other edge declared faulty costs at least one. -/
def fee (good anchored r s : Bool) (c d : Level) : Cost :=
  if good then 0 else if anchored && ((r == s) == ((c.1 == d.1) && (c.2 == d.2))) then 2 else 1

def bitCount (b : Bool) : Cost := if b then 1 else 0

theorem four_cost_and_equality_pattern
    (ab ac ad bc bd cd ra rb rc rd : Bool) (ca cb cc ce : Level)
    (h : (valid ab ra rb ca cb && valid ac ra rc ca cc && valid ad ra rd ca ce &&
          valid bc rb rc cb cc && valid bd rb rd cb ce && valid cd rc rd cc ce) = true) :
    let a := ab || ac || ad
    let b := ab || bc || bd
    let c := ac || bc || cd
    let d := ad || bd || cd
    let paid := fee ab (a && b) ra rb ca cb + fee ac (a && c) ra rc ca cc +
      fee ad (a && d) ra rd ca ce + fee bc (b && c) rb rc cb cc +
      fee bd (b && d) rb rd cb ce + fee cd (c && d) rc rd cc ce
    4 ≤ paid ∧ (paid = 4 →
      bitCount ab + bitCount ac + bitCount ad + bitCount bc + bitCount bd + bitCount cd = 4) := by
  simp only [valid, fee, bitCount] at *
  bv_decide

#print axioms four_cost_and_equality_pattern
end FourEvenTriplesWeakFaults
