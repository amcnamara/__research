import PhysicalPnp.WiringGroundMeanFamily
import PhysicalPnp.WiringStreamParse
import PhysicalPnp.WiringSoftGroundPacking

/-! Enumerate one-bit settings on actual matched rings. Compute the energy
directly at the three numeric endpoints and independently count conflicts. -/
open PhysicalPnp

private def census (j : ℕ) (live : Bool) : IO Unit := do
  let n := WiringGroundMean.stations j
  let p := WiringGroundMean.copy j live
  let sites := (List.finRange n).toArray.map fun i => (i.val,(SharingCircle.rot n i).val,(p i).val)
  let file := WiringGroundMean.file j live
  let some clauses := WiringStreamParse.read file | throw (IO.userError "Invalid target.")
  unless clauses.length==12*n do throw (IO.userError "Missing station packets.")
  let mut minimum := 6*n+1
  let mut groundStates := 0
  let mut alpha := 0
  for mask in [:2^n] do
    let mut energy := 0
    let mut selected := 0
    let mut pairs := 0
    for (i,a,b) in sites do
      let x := (mask.testBit i).toNat
      let y := (mask.testBit a).toNat
      let z := (mask.testBit b).toNat
      let r := (x+y+z:ℤ)-1
      energy := energy + x + (r^2).toNat
      selected := selected+x
      pairs := pairs+x*y+y*z+z*x
    unless energy+2*selected==n+2*pairs do throw (IO.userError "Pair expansion failed.")
    if pairs==0 then alpha := max alpha selected
    if energy<minimum then
      minimum := energy
      groundStates := 1
    else if energy==minimum then
      groundStates := groundStates+1
  let expected := if live then j+4 else j+6
  unless minimum==expected && minimum+2*alpha==n do throw (IO.userError "Wrong ground energy or packing.")
  IO.println s!"N={n}, SAT={live}, bits={file.length}, settings={2^n}, minimum={minimum}, maximum packing={alpha}, minimizing settings={groundStates}."

def main : IO Unit := do
  for j in [0,1] do
    census j true
    census j false
