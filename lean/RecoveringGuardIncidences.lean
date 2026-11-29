import Std.Tactic

/-! Native ground tables for a variable absent from the tested clause,
and the signed decision after entrywise relative frequency errors. -/
namespace RecoveringGuardIncidences

private def bit (v : Bool) : Nat := if v then 1 else 0

/-- The variable can be set to one only at an active gate. All three tested clause
variables are forced zero by their own gates and do not include this variable. -/
def absent (gate clause a b c : Bool) : Nat :=
  ([false,true].map fun x =>
    if x && !gate then 0 else if clause then bit a + bit b + bit c else 1).sum

theorem absent_entries (g z a b c : Bool) :
    absent g z a b c = (1 + bit g) * (if z then bit a + bit b + bit c else 1) := by
  cases g <;> cases z <;> cases a <;> cases b <;> cases c <;> decide

theorem absent_determinant (a b c : Bool) :
    (absent false false a b c : Int) * (absent true true a b c : Int) -
    (absent false true a b c : Int) * (absent true false a b c : Int) = 0 := by
  cases a <;> cases b <;> cases c <;> decide

private def lo (n : Nat) : Int := 511 * (2^20 * (n : Int))
private def hi (n : Nat) : Int := 513 * (2^20 * (n : Int) + 1)

/-- Here (1,u,2,w) is the ground table. The hidden thermal sum adds at most
2^-20 per entry and the four measured masses have relative error at most 1/512. -/
private def below (u w : Nat) : Int := 2 * (lo 1 * lo w - hi u * hi 2)
private def above (u w : Nat) : Int := 2 * (hi 1 * hi w - lo u * lo 2)

theorem incident_threshold (negative b c : Bool) :
    let k := bit b + bit c
    let u := k + bit negative
    let w := 2*k+1
    if negative then above u w < -(hi 1)^2 else (hi 1)^2 < below u w := by
  cases negative <;> cases b <;> cases c <;> decide

theorem absent_threshold (a b c : Bool) :
    let u := bit a + bit b + bit c;
    -(lo 1)^2 < below u (2*u) ∧ above u (2*u) < (lo 1)^2 := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms absent_entries
#print axioms absent_determinant
#print axioms incident_threshold
#print axioms absent_threshold

end RecoveringGuardIncidences
