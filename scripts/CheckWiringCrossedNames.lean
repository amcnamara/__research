import PhysicalPnp.WiringCrossedNamesSpelling
import PhysicalPnp.WiringCrossedNamesWork
import PhysicalPnp.WiringCrossedControls

/-! Run with `lake env lean --run scripts/CheckWiringCrossedNames.lean`. -/
open PhysicalPnp
open WiringCrossed
open WiringCrossedNames

private def instructions (ps : Program k) : List (List ℕ) :=
  List.ofFn (fun j=>List.ofFn (fun i=>(ps j i).val))

private def sockets (name : SharingCircle.Site (12*k)→ℕ) : List (List ℕ) :=
  List.ofFn (fun i=>List.ofFn fun j=>name (i,j))

private def compareFile (title : String) (ps : Program k) (pad : ℕ) (expected : Bool) : IO Nat := do
  let w:=spellWith pad ps (demoNames k)
  let answer:=WiringCrossedNames.read w
  let reg:=Work.report w
  let some ⟨n,r⟩:=reg.value | throw (IO.userError "failed to recover a valid installation")
  unless answer==some expected && instructions r.programs.get==instructions ps &&
      sockets r.name==sockets (demoNames k) do
    throw (IO.userError s!"{title} returned {answer}")
  IO.println s!"{title}  stations={12*n}  pad={pad}  bits={w.length}  registration-work={reg.work}  SAT={expected}"
  return w.length

def main : IO Unit := do
  let smallYes ← compareFile "one/yes" (fun _ : Fin 1=>Controls.positive) 0 true
  let smallNo ← compareFile "one/no" (fun _ : Fin 1=>Controls.negative) 0 false
  let pattern (i : Fin 2) := decide (i=1)
  let bigYes ← compareFile "crossed/yes" (Controls.forced pattern true) 1 true
  let bigNo ← compareFile "crossed/no" (Controls.forced pattern false) 1 false
  unless smallYes==smallNo && bigYes==bigNo do
    throw (IO.userError "the paired input lengths differ")
  let ps : Program 1 := fun _=>Controls.positive
  let collision:=spell ps (fun _=>7)
  let truncated:=(spell ps (demoNames 1)).dropLast
  unless (recognize collision).isNone && (recognize truncated).isNone do
    throw (IO.userError "accepted an aliased or truncated file")
  IO.println "colliding names and truncated file both unsupported"
