import PhysicalPnp.WiringCrossingDefectReaderWork
import PhysicalPnp.WiringCrossedNamesSpelling

/-! Exercise the public binary reader, including sparse noncanonical names
and a malformed input. Run with `lake env lean --run scripts/CheckWiringCrossingDefect.lean`. -/
open PhysicalPnp
open WiringCrossingDefect

private def renamed (j : ℕ) (live : Bool) : Word :=
  let n := cells j*6
  let F := SharingCircle.formula (SharingCircle.rot n) (program j live)
  let name (u : SharingCircle.Site n) := 19+31*(n*4-1-(finProdFinEquiv u).val)
  BinarySATRaw.code (WiringCrossedNames.spelling 2 (F.relabel name))

private def test (w : Word) (expected : Bool) (title : String) : IO Unit := do
  let answer := Reader.read w
  unless answer==some expected do
    throw (IO.userError s!"{title} returned {answer}")
  IO.println s!"{title}, {w.length} bits, SAT={expected}"

def main : IO Unit := do
  for j in [0,1,2] do
    for b in [false,true] do
      test (file j b) b s!"canonical {cells j} cells"
      if j≤1 then test (renamed j b) b s!"renamed {cells j} cells"
  for b in [false,true] do
    let result := Reader.Work.raw (renamed 0 b)
    unless result.value==some b do throw (IO.userError "meter disagrees")
    IO.println s!"renamed single cell, parse work plus name comparisons={result.work}"
  unless (Reader.read ((file 0 true).dropLast)).isNone do
    throw (IO.userError "truncated file accepted")
