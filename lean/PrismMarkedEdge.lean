import Std

namespace PrismMarkedEdge

/-- Solve the remaining two names of each of four bundles in order. The three
    inter-bundle measurements have targets t, 0, 0. -/
def last (a b c d t first : Bool) : Bool :=
  let r := first ^^ a
  let s := (r ^^ t) ^^ b
  let u := s ^^ c
  u ^^ d

theorem path (a b c d t first : Bool) :
    (first ^^ last a b c d t first) = (a ^^ b ^^ c ^^ d ^^ t) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> cases first <;> decide

theorem forced_partner (x y target : Bool) :
    (x ^^ y) = target ↔ y = (x ^^ target) := by
  cases x <;> cases y <;> cases target <;> decide

/-- Counts at an edge after summing the other vertices. e is the both-vacant
    count. Each availability is bounded below by deleting at most five neighbors. -/
theorem paid_range (e a b : Nat) (ha : a ≤ e) (hb : b ≤ e)
    (ea : e ≤ 32*a) (eb : e ≤ 32*b) :
    e+a+b ≤ 17*(a+b) ∧ 3*(a+b) ≤ 2*(e+a+b) := by omega

/-- Strict inside the interval costs at least one count in both directions.
    Clear denominator 102 times the total count. -/
theorem interior_margin (wins total : Nat)
    (lo : total < 17*wins) (hi : 3*wins < 2*total) :
    37*total + 2 ≤ 102*wins+31*total ∧
    102*wins + 2 ≤ 37*total+31*total := by omega

/-- The two extreme marker laws charge exactly matching anchor scalars. -/
theorem anchored (a b : Nat) :
    51*(2*1088*a + 64*3*b) = (3*1088)*(34*a + 3*b) := by omega

theorem literal_gap :
    2*10000*13186*1097 > (10000+4)*20771*1097+2*10000*70*20771 := by decide

#print axioms path
#print axioms forced_partner
#print axioms paid_range
#print axioms interior_margin
#print axioms anchored
#print axioms literal_gap
end PrismMarkedEdge
