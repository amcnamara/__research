import Std

namespace PartialDemandCrossing

/-- d omitted groups, a aligned, b reversed, and the measured root fixed. -/
def Miss (d z : Int) : Prop := d ≤ z ∨ z ≤ -d-3

theorem rangeTest (m d a b r : Int) (size : m = 1 + d + a + b)
    (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (first : r = 13 ∨ r = 14) :
    let n := 43 + 30*(a+b)
    let floor := max 0 (max (15*m - 30*d - 30*b) (30*b - 15*m - 13))
    (¬(floor ≤ r ∧ r ≤ n-floor)) ↔ Miss d (a-b) := by
  dsimp only [Miss]
  omega

/-- A failed trial dropping to success has one of two signs.
The complementary success selects the upper edge. -/
theorem crossing (d z z' : Int) (hd : 0 < d)
    (step : z' = z-2 ∨ z' = z+2)
    (before : Miss d z) (after : ¬Miss d z') (opp : ¬Miss d (-z)) :
    (z = d ∨ z = d+1) ∧ z' = z-2 := by
  unfold Miss at *
  omega

/-- Every step leaving the positive interval passes both required tests. -/
theorem leaving (d z z' : Int) (hd : 0 < d) (large : d ≤ z)
    (small : z' < d) (step : z' = z-2 ∨ z' = z+2) :
    Miss d z ∧ ¬Miss d z' ∧ ¬Miss d (-z) := by
  unfold Miss
  omega

/-- A flip of an aligned coordinate or substitution of a reversed one
    decreases the statistic by two. The other options leave or increase it. -/
theorem decoded (d z : Int) (hd : 0 < d) (bound : z = d ∨ z = d+1) :
    ¬Miss d (z-2) ∧ Miss d z ∧ Miss d (z+2) := by
  unfold Miss
  omega

/-- The whole-group ceiling fits whenever twice as many ordinary
    groups remain available as are to be omitted. -/
theorem rounding (m h : Nat) (hh : 1 ≤ h) (room : 2*((h+29)/30) < m) :
    let d := (h+29)/30
    1 ≤ d ∧ h ≤ 30*d ∧ 30*d < h+30 ∧ d ≤ m-1-d := by
  dsimp only
  omega

#print axioms rangeTest
#print axioms crossing
#print axioms leaving
#print axioms decoded
#print axioms rounding
end PartialDemandCrossing
