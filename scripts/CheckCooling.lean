import PhysicalPnp.QuantumCoolingPinnedCircuit

open PhysicalPnp

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def finiteCapacity : IO Unit := do
  let good : Finset (Fin 7) := {1,4}
  let seed : Fin 2 := 1
  let shuffle := QuantumCoolingPermutation.arrange good seed
  let labels := (List.finRange 7).map fun i => shuffle (i,seed)
  expect ((labels.filter (fun pair=>pair.1∈good)).length==4) "Closed rearrangement lost a target slot"
  expect (labels.eraseDups.length==7) "Joint permutation lost data"
  IO.println s!"Closed 7-state system and 2-state reservoir, accepted fraction 4/7, joint outputs {labels}."

private def signedUnits : IO Unit := do
  let w := fun i : Fin 100 => i.val%3==0
  let input := HistoryCNF.serialize (QuantumCoolingPinned.formula w)
  let read := QuantumCoolingPinned.scan .top input
  expect (read.1==List.ofFn w && read.2==input.length) "Signed-clause scan lost information"
  let gates := QuantumCoolingPinned.rawCircuit 100 input
  let initial := fun i : Fin 100 => i.val%3==2
  let final := QuantumCoolingPermutation.run gates (initial,fun _=>false)
  expect ((List.ofFn final.1)==List.ofFn w && (List.ofFn final.2)==List.ofFn initial) "Reversible circuit failed"
  expect (gates.length==134 && PairHiddenQuantumCircuit.gateCount 20==200) "Incorrect physical gate count"
  let tickets := List.ofFn fun (i : Fin 100) =>
    (w i, List.ofFn fun (j : Fin 9)=>i.val != 50 && j.val==0)
  let sampled := QuantumCoolingPinned.sweep tickets
  expect (sampled.2==900 && sampled.1==List.ofFn (fun (i : Fin 100)=>if i.val=50 then !(w i) else w i))
    "Fair tape failed the one-defect control"
  IO.println s!"100 signed units, {read.2} file bits, {gates.length} register gates, 200 graph gates, {sampled.2} coin inspections."

def main : IO Unit := do
  finiteCapacity
  signedUnits
