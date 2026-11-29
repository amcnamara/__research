import Std.Tactic

namespace IncludedRowBoundaryWeights

/-- s,t are the two ports, u,v are the two central spins, and the
second arm incident to t reverses its preferred parity. -/
def cell (A B C : Bool → Nat) (s t u v : Bool) : Nat :=
  A (s != u) * A (s != v) * B (t != u) * B (!(t != v)) * C (u != v)

def cellMass (A B C : Bool → Nat) (s t : Bool) : Nat :=
  cell A B C s t false false + cell A B C s t false true +
  cell A B C s t true false + cell A B C s t true true

theorem reverseAndExchange (A B C : Bool → Nat) (s t u v : Bool) :
    cell A B C s (!t) v u = cell A B C s t u v := by
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp [cell, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The same interchange works for all three arbitrary integer edge tables.
The exact algorithm applies this at each supplied positive rational row
weight after clearing its common denominators. -/
theorem constantBoundary (A B C : Bool → Nat) (s t : Bool) :
    cellMass A B C s t = cellMass A B C false false := by
  cases s <;> cases t <;>
    simp [cellMass, cell, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def leftSum (first : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => first + leftSum b rest

def lastValue (first : Nat) : List Nat → Nat
  | [] => first
  | b :: rest => lastValue b rest

/-- After a common denominator is cleared, the width of the upper/lower
quadrature bracket telescopes to its two endpoint values. -/
theorem stepSums (first : Nat) (rest : List Nat) :
    leftSum first rest + lastValue first rest = rest.sum + first := by
  induction rest generalizing first with
  | nil => simp [leftSum, lastValue]
  | cons b rest ih =>
    simp only [leftSum, lastValue, List.sum_cons]
    have h := ih b
    omega

#print axioms reverseAndExchange
#print axioms constantBoundary
#print axioms stepSums

end IncludedRowBoundaryWeights
