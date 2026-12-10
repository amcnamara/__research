import Std

namespace SquareHostSubdividedArc

def val (x : Bool) : Nat := if x then 1 else 0

/-- The two square balance equations allow exactly equal boundary bits. -/
theorem boundary (left right : Bool) :
    (∃ x y z : Bool, val left + val x = val y + val z ∧
      val y + val z = val x + val right) ↔ left = right := by
  cases left <;> cases right <;> decide

/-- One missing off-diagonal edge has precisely the two flow pin alternatives. -/
theorem branches (row col : Bool) :
    (row = true → col = true) ↔ row = false ∨ col = true := by
  cases row <;> cases col <;> decide

/-- Two disjoint matching edges and one connector give a unique matching of size two.
    The three booleans denote the first diagonal, connector, and second diagonal. -/
theorem uniqueOnPath (a cross b : Bool)
    (left : ¬ (a = true ∧ cross = true))
    (right : ¬ (cross = true ∧ b = true))
    (size : val a + val cross + val b = 2) :
    a = true ∧ cross = false ∧ b = true := by
  cases a <;> cases cross <;> cases b <;> simp_all [val]

#print axioms boundary
#print axioms branches
#print axioms uniqueOnPath
end SquareHostSubdividedArc
