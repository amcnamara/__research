import PhysicalPnp.ClauseLinearWord
import PhysicalPnp.ClausePairFrequency
import PhysicalPnp.ClausePairProbeWork
import PhysicalPnp.ParityShareSAT

open PhysicalPnp

private def expect (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s)

private def signedInputs : IO Unit := do
  for yes in [false,true] do
    let F := ClausePairObservation.formula yes
    let scan := ClausePairProbe.scanReport F
    let dead := (List.finRange 11).flatMap fun i=>
      [false,true].filterMap fun b=>if (if b then (scan.value.get i).2 else (scan.value.get i).1)
        then some (i.val,b) else none
    let expected := if yes then [(0,true)] else [(0,false),(0,true)]
    expect (dead==expected && (ClausePairProbe.findModel F).isSome==yes) "Conditional exclusions or model differ"
    let f := ClausePairFrequency.frequency (3/4) (ClausePairObservation.signAt yes 7) 2 true
    expect (f==(if yes then 15/31 else 16/31)) "Incorrect isolated OR frequency"
    IO.println s!"13 clauses, SAT {yes}, exclusions {dead}, {scan.work} indexed scan operations, isolated frequency {f}."
    let w := ClauseLinearWord.cubeFile yes
    let out := ClauseLinearProbe.rawReport w
    expect (out.value==some false) "A one-site binary residual incorrectly refuted the linear file"
    let witness := ClauseLinearCover.lift (ClauseLinearWord.cubeSource yes) (ClauseOverlapCube.row 2)
    expect ((ClauseLinearWord.cube yes).eval witness==yes) "Lifting 010 to the linear control failed"
    IO.println s!"48 clauses, SAT {yes}, {w.length} bits, 70 signed clamps, {out.work} indexed operations."

private def spinReadings : IO Unit := do
  for yes in [false,true] do
    let F := ParityShareSAT.control yes
    let configurations := Transmission.assignments 3
    let weight := fun x : Fin 3→Bool=>(3/4:ℚ)^ParityShareSAT.energy F (fun p=>x p.2)
    let Z := (configurations.map weight).sum
    let odd := ((configurations.filter fun x=>x 0 ^^ x 1 ^^ x 2).map weight).sum/Z
    expect (odd==(if yes then 4/7 else 1/2)) "Incorrect three-spin Gibbs probability"
    for i in List.finRange 3 do
      for j in List.finRange 3 do
        if i≠j then
          for a in [false,true] do
            for b in [false,true] do
              let count := ((configurations.filter fun x=>x i==a && x j==b).map weight).sum
              expect (count/Z==1/4) "Incorrect full-system pair probability"
    IO.println s!"Three-spin board, SAT {yes}, partition {Z}, each distinct-pair setting 1/4, odd parity {odd}."

def main : IO Unit := do
  signedInputs
  spinReadings
