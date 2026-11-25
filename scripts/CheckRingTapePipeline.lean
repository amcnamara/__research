import PhysicalPnp.SingleRailTapeWriter
import PhysicalPnp.RingTapeSourceRun
import PhysicalPnp.RingTapeInspect
import PhysicalPnp.WiringCrossedNamesSpelling
import PhysicalPnp.WiringContextualCensus

/-! Exercise the native compiler stages against their separately defined
reference outputs. The all-input, fresh-tape clock is SingleRailSAT.file_writes. -/
open PhysicalPnp
open SharingCircle (Order Triple)

private def checkInput (w : Word) : IO Unit := do
  let F := (WiringSATTriples.source w).formula
  let packed := RingTapeSource.Machine.inspect w
  unless packed==RingTapeSource.render F do throw (IO.userError "Packed-name mismatch.")
  let rows := RingTapeTriples.Native.write packed
  unless rows==RingTapeTriples.bytes F do throw (IO.userError "Incorrect ternary board.")
  IO.println s!"Input {w.length} bits, packed source {packed.length} bits, triple fields {rows.length} bits."

private def slot : RingTapeOrbit.Reg→Fin 13
  | .outerCursor=>0 | .outerKey=>1 | .outerIndex=>2 | .innerCursor=>3 | .innerKey=>4 | .innerIndex=>5
  | .zero=>6 | .found=>7 | .answer=>8 | .count=>9 | .scratch=>10 | .group=>11 | .phase=>12

private theorem slot_injective : Function.Injective slot := by decide +kernel

private def inspectBoard := RingTape.Inspect.inspect slot RingTapeColumns.machine

private theorem inspectBoard_eq (w : Word) : inspectBoard w=RingTapeColumns.write w :=
  RingTape.Inspect.inspect_eq _ slot_injective _ _

private def checkBoard (F : List (Triple ℕ)) : IO Unit := do
  let input := RingTape.keys (F.flatMap Triple.sites)
  let actual := inspectBoard input
  let (e,p) := WiringTripleRouting.compile F
  let order := RingTapeColumns.order F
  unless actual==RingTapeSchedule.input e p order && order.length==30*F.length do
    throw (IO.userError "A numbered junction differs from the three routing permutations.")
  IO.println s!"{F.length} source triples, {order.length} routed rows, {actual.length} table bits."

private def checkSchedule (n : ℕ) : IO Unit := do
  let e := SharingCircle.rot n
  let p := e.symm
  let order := (List.finRange n).reverse
  let actual := RingTapeSchedule.output (RingTapeSchedule.input e p order)
  let target := SharingCircle.word (SharingCircle.rot (n*7)) (WiringSingleRail.copies e p)
  unless actual==target do throw (IO.userError "The reversed table produced a different ring.")
  IO.println s!"{n} unordered rows, {n*7} single-rail stations, {actual.length} output bits."

private def checkContext : IO Unit := do
  let F := WiringContextual.board
  let P := WiringContextual.projector
  unless F.length==30 && WiringContextual.Raw.word.length==3535 &&
    F.all (fun t=>decide (P t.a+P t.b+P t.c=1 ∧ P t.a*P t.b=0 ∧ P t.b*P t.c=0 ∧ P t.a*P t.c=0)) do
    throw (IO.userError "Source measurement is not a projective resolution.")
  let parsed := WiringSATTriples.source WiringContextual.Raw.word
  let m := (WiringSATTriples.board WiringContextual.Raw.word).length
  unless parsed.names.length==40 && parsed.formula.length==120 && m==1483 && (30*m)*7==311430 do
    throw (IO.userError "Unexpected contextual source or compiled dimensions.")
  IO.println s!"Eighteen-ray test: 30 projective rows, {m} compiled triples, {(30*m)*7} stations."

def main : IO Unit := do
  checkInput []
  checkInput [false]
  let padded := BinarySATRaw.code (WiringCrossedNames.spelling 1 [[(0,true)],[(0,false)]])
  checkInput padded
  checkBoard []
  checkBoard [⟨0,0,0⟩]
  checkBoard [⟨2,0,1⟩,⟨1,2,0⟩]
  for n in [0,1,2,3] do checkSchedule n
  checkContext
