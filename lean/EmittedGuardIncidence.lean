import Std.Tactic

/-! Original zero-energy clause multiplicities and interval sign tests for guard incidences. -/
namespace EmittedGuardIncidence

private def bit (b : Bool) : Nat := if b then 1 else 0

/-- At zero energy the two clamped old gates force raw zero on their lanes.
The focal lane can take zero, or one when its variable gate is active. -/
def ground (gate clause s b c : Bool) : Nat :=
  ([false,true].map fun x =>
    if x && !gate then 0 else if clause then bit (Bool.xor x s) + bit b + bit c else 1).sum

theorem ground_entries (gate clause s b c : Bool) :
    ground gate clause s b c =
      (if gate then (if clause then 2*(bit b + bit c)+1 else 2)
       else (if clause then bit b + bit c + bit s else 1)) := by
  cases gate <;> cases clause <;> cases s <;> cases b <;> cases c <;> decide

theorem ground_determinant (s b c : Bool) :
    (ground false false s b c : Int)*(ground true true s b c : Int) -
    (ground false true s b c : Int)*(ground true false s b c : Int) =
    (if s then -1 else 1) := by
  cases s <;> cases b <;> cases c <;> decide

private def scale : Int := 2^20
private def scaled (a z s b c : Bool) : Int := scale*(ground a z s b c : Int)

/-- Lower endpoint for the signed determinant of a scaled table with every
entry between its ground value and that value plus one unit. -/
def worstSignedDet (s b c : Bool) : Int :=
  let a := scaled false false s b c
  let u := scaled false true s b c
  let v := scaled true false s b c
  let w := scaled true true s b c
  if s then u*v-(a+1)*(w+1) else a*w-(u+1)*(v+1)

theorem thermal_interval_margin (s b c : Bool) :
    2*worstSignedDet s b c > (2^20 : Int)^2 := by
  cases s <;> cases b <;> cases c <;> decide

/-- A cut splitting few cells still has a linear number of long pure-to-pure arcs. -/
theorem long_pure_arcs (t mixed across short long : Nat)
    (expansion : 3*t ≤ 20*across+169*mixed) (few : 256*mixed ≤ t)
    (shortBudget : 16*short ≤ t) (charge : across ≤ short+long) :
    t ≤ 20*long := by omega

#print axioms ground_entries
#print axioms ground_determinant
#print axioms thermal_interval_margin
#print axioms long_pure_arcs

end EmittedGuardIncidence
