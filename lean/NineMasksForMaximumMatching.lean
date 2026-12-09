import Std.Tactic

namespace NineMasksForMaximumMatching

/-- Ascending between these incidence words loses at least one named edge. -/
def dropCost (lower upper : Nat) : Nat :=
  if lower &&& upper = lower then 0 else 1

/-- The nine restrictions of the seven-edge host, after naming its full matching 69.
The masks, maximum-word lists and baseline ranks are independently enumerated in the checker. -/
theorem five_decreases
    (w d : Nat → Nat)
    (step : ∀ a b, a &&& b = a → d a + dropCost (w a) (w b) ≤ d b)
    (base18 : 1 ≤ d 18) (base19 : 2 ≤ d 19)
    (at18 : w 18 = 2 ∨ w 18 = 16)
    (at19 : w 19 = 1 ∨ w 19 = 2 ∨ w 19 = 16)
    (at22 : w 22 = 20) (at23 : w 23 = 5 ∨ w 23 = 20)
    (at63 : w 63 = 41) (at82 : w 82 = 66)
    (at83 : w 83 = 65 ∨ w 83 = 66)
    (at123 : w 123 = 41) (at127 : w 127 = 69) : 5 ≤ d 127 := by
  have p1 := step 18 22 (by decide)
  have p2 := step 18 82 (by decide)
  have p3 := step 19 23 (by decide)
  have p4 := step 19 83 (by decide)
  have p5 := step 22 23 (by decide)
  have p6 := step 82 83 (by decide)
  have p7 := step 23 63 (by decide)
  have p8 := step 83 123 (by decide)
  have p9 := step 63 127 (by decide)
  have p10 := step 123 127 (by decide)
  rcases at18 with a | a <;> rcases at19 with b | b | b <;>
    rcases at23 with c | c <;> rcases at83 with e | e <;>
    simp (config := { decide := true }) [dropCost, a, b, c, e, at22, at63, at82, at123, at127]
      at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 <;> omega

#print axioms five_decreases
end NineMasksForMaximumMatching
