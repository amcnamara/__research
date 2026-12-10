import Std

namespace MeasuredCoverChoice

/-- Every element has at least one incidence and the three shore sizes are equal.
Summing the odd incidence demands gives the second hypothesis. -/
theorem weighted_gap (b triples singles : Nat)
    (hits : 3 * b ≤ 3 * triples + singles)
    (odd_demands : (triples + singles) % 2 = b % 2) :
    (triples = b ∧ singles = 0) ∨ b + 2 ≤ triples + singles := by
  omega

/-- A cubic graph on twice the shore size satisfies the displayed degree bound. -/
theorem equality_at_a_shore (shore selected internal : Nat)
    (degree : 3 * selected ≤ 3 * shore + internal) :
    selected ≤ shore + internal ∧
      (selected = shore + internal → selected = shore ∧ internal = 0) := by
  omega

/-- Clear common probability denominators. A half with no cover receives at most
the tail, even if both surviving halves have unrelated ground multiplicities. -/
theorem choose_surviving_half (left right : Prop) (den p estimate tail err : Nat)
    (no_left : ¬left → p ≤ tail) (no_right : ¬right → den ≤ p + tail)
    (above : estimate ≤ p + err) (below : p ≤ estimate + err)
    (margin : 2 * (tail + err) < den) :
    if den ≤ 2 * estimate then left else right := by
  by_cases h : den ≤ 2 * estimate
  · simp only [h, if_true]
    apply Classical.byContradiction
    intro dead
    have := no_left dead
    omega
  · simp only [h, if_false]
    apply Classical.byContradiction
    intro dead
    have := no_right dead
    omega

#print axioms weighted_gap
#print axioms equality_at_a_shore
#print axioms choose_surviving_half
end MeasuredCoverChoice
