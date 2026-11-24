import PhysicalPnp.PairHiddenQuantumThermalReadout

open PhysicalPnp

private def expect (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

private def pentagon : IO Unit := do
  let words := (List.range 32).map fun k => fun (_ : Fin 1) (i : Fin 5) => k.testBit i.val
  for m in words do
    for z in words do
      expect (PairHiddenQuantumTensor.read m z == (if m = z then 1 else 0))
        "A global outcome probability differs from its prepared word"
    for i in List.finRange 5 do
      for j in List.finRange 5 do
        if i < j then
          for r in List.finRange 4 do
            for c in List.finRange 4 do
              let entry := PairHiddenQuantumTensor.two m (0,i) (0,j)
                (r.val.testBit 0) (r.val.testBit 1) (c.val.testBit 0) (c.val.testBit 1)
              expect (entry == (if r=c then 1/4 else 0)) "A two-qubit reduced state differs from I/4"
  IO.println "One pentagon, 1,024 global outcomes and 5,120 two-qubit matrix entries checked."

private def raw (w : Word) (yes : Bool) : IO Unit := do
  let E := PairHiddenQuantumCold.cost w
  let q := PairHiddenQuantumCold.cold (PairHiddenQuantumCold.blocks w)
  let labels := (List.range (2^(5*PairHiddenQuantumCold.blocks w))).map fun k =>
    fun (s : Fin (PairHiddenQuantumCold.blocks w)) (i : Fin 5) => k.testBit (5*s.val+i.val)
  let mut hits := 0
  let mut acceptedWeight : ℚ := 0
  let mut weightedEnergy : ℚ := 0
  let mut partition : ℚ := 0
  for m in labels do
    let energy := E m
    let weight := q^energy
    partition := partition+weight
    weightedEnergy := weightedEnergy+(energy:ℚ)*weight
    if let some r := PairHiddenQuantumWitness.check w m then
      expect (energy==0 && (r.input.formula.eval r.assignment)) "Invalid witness from the quantum label"
      hits := hits+1
      acceptedWeight := acceptedWeight+weight
    else
      expect (energy != 0) "A zero-energy label lost its witness"
  let success := acceptedWeight/partition
  let mean := weightedEnergy/partition
  expect (if yes then (4/5≤success && mean≤1/4) else (success==0 && 1≤mean)) "Cold SAT bounds failed"
  IO.println s!"Raw {w}, {labels.length} graph labels, {hits} checked witnesses, success {success}, mean energy {mean}."

def main : IO Unit := do
  pentagon
  raw [false] true
  raw [true] false
