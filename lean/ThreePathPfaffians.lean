/- Boolean products and sums in the coefficient calculation for three
   parity-coupled choice paths. The identification of the Pfaffians with
   these expressions and the polynomial calculus bounds are separate. -/
namespace ThreePathPfaffians

def repeated (a b c : Bool) : Bool := (a && b) ^^ (a && c) ^^ (b && c)
def distinct (u v b c adj : Bool) : Bool :=
  ((u ^^ v) && (b ^^ c)) ^^ (adj && v && c)

theorem isolate (a b c : Bool) :
    repeated a b c ^^ (a && repeated a b c) ^^ (b && repeated a b c) =
      (a && b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem cross (u v b c adj : Bool) :
    (c && distinct u v b c adj) ^^ ((u ^^ v) && (b && c)) =
      ((c && u) ^^ ((!adj) && c && v)) := by
  cases u <;> cases v <;> cases b <;> cases c <;> cases adj <;> rfl

theorem disjoint (e f p q : Bool) :
    (e && ((e && f) ^^ (p && q))) ^^ (q && (e && p)) = (e && f) := by
  cases e <;> cases f <;> cases p <;> cases q <;> rfl

#print axioms isolate
#print axioms cross
#print axioms disjoint

end ThreePathPfaffians
