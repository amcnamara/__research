import PhysicalPnp.QuantumSearchDecisionLight
import PhysicalPnp.QuantumSearchClassical
import PhysicalPnp.QuantumCausalRoutingVector
import PhysicalPnp.QuantumRawParityPairsSetup
import PhysicalPnp.QuantumRawParityMachine
import PhysicalPnp.ReversibleLineComplexity
import PhysicalPnp.LastSymbolMachine

open PhysicalPnp

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

/-- Four entries with amplitude 1/2, reflected about the common uniform vector. -/
private def diffusion : IO Unit := do
  for marked in List.finRange 4 do
    let signed := fun j : Fin 4 => if j=marked then (-1/2:ℚ) else 1/2
    let twiceMean := ((List.ofFn signed).sum)/2
    let result := List.ofFn (fun j=>twiceMean-signed j)
    require (result==List.ofFn (fun j : Fin 4=>if j=marked then (1:ℚ) else 0))
      "A marked suffix failed exact recovery"
  IO.println "One fixed four-address reflection recovered each marked suffix with amplitude one."

private def rawDecision : IO Unit := do
  let w := fun i : Fin 100=>i.val%3==0
  let yes := QuantumSearchDecisionRaw.raw w (w 0)
  let no := QuantumSearchDecisionRaw.raw w (!w 0)
  let flips := ((yes.zip no).zipIdx).filterMap (fun ((a,b),i)=>if a==b then none else some i)
  require (yes.length==1652 && no.length==1652 && flips==[1648]) "Unexpected signed-word geometry"
  require (QuantumSearchDecisionRaw.read yes && !QuantumSearchDecisionRaw.read no) "Native scanner simulation failed"
  let t := yes.length-4
  let line := QuantumSearchDecisionLight.line
  for (file,verdict) in [(yes,true),(no,false)] do
    if large : 6≤file.length then
      let first : Fin file.length := ⟨2,by omega⟩
      let last : Fin file.length := ⟨file.length-4,by omega⟩
      let moved := QuantumCausalRouting.vectorMove first last.val last.isLt ⟨file.toArray,by simp⟩
      require ((!moved.get ⟨0,by omega⟩)==verdict) "The reversible sweep failed at the origin"
    else throw (IO.userError "The two-port file is too short")
    let initial := segment (line.start file) (-(t:ℤ)) (2*t+1)
    let (observed,work) := contract line.tick t initial
    require ((observed.map line.read)==[verdict] && work==t*t) "Local signal or finite cone cost disagrees"
  IO.println s!"24-state local line reached the correct answer after {t} ticks, {t*t} local updates per simulated cone."
  let recovered := QuantumSearchClassical.recover (QuantumSearchClassical.leading w)
    (decide (QuantumSearchClassical.ask (QuantumSearchClassical.leading w)=w))
  require (List.ofFn recovered==List.ofFn w) "One classical equality reply failed"
  for first in [false,true] do
    for middle in [false,true] do
      let v : Fin 3→Bool := ![first,middle,!first]
      for last in [false,true] do
        let src := QuantumSearchDecisionRaw.raw v last
        let target := (List.ofFn fun x : Fin 8 =>
          (QuantumSearchDecisionRaw.formula v last).eval (fun j=>x.val.testBit j.val)).count true
        require ((target==1)==QuantumSearchDecisionRaw.read src && (target==if first==last then 1 else 0))
          "A small public verdict disagreed with exhaustive SAT"
  IO.println s!"100 sites, {yes.length} bits per file, flipped offsets {flips}, verdicts yes and no. Eight small files agreed with exhaustive SAT."

private def signedChain : IO Unit := do
  let m := 100
  let (offsets,work) := QuantumRawParityPairs.directory m
  let schedule := QuantumRawParityPairs.schedule m
  require (work==281690 && schedule.length==50) "Unexpected parity schedule cost"
  for flip in [false,true] do
    let signs := fun i : Fin m=>if i.val==0 then flip else i.val%3==0
    let file := QuantumRawParity.word signs
    let bytes := file.toArray
    let expected := (List.ofFn signs).foldr Bool.xor false
    require (file.length==6237 && QuantumRawParity.ordinary file==expected) "Sequential parity check disagrees"
    require ((List.finRange m).all (fun i=>(bytes[offsets.get i]!)==signs i)) "A public sign offset is incorrect"
    let answer := QuantumRawParityPairs.parity (fun i=>bytes[i.val]!) schedule
    require (answer==expected) "The relative phase on the final pair is wrong"
  IO.println s!"Both 6237-bit parity controls agreed with the one-pass reader using {schedule.length} coherent pairs and {work} public offset comparisons."

private def nativeCircuit (x : Word) (expected : Bool) (size count : ℕ) : IO Unit := do
  let machine := LastSymbolControl.verifier
  let ticks := 2*(x.length+1)+1
  let cells := ReversibleLine.space x.length ticks
  let gates := ReversibleLine.program x.length ticks
  require (cells==size && gates.length==count) "Wrong physical resource count for the native circuit"
  let mut row := (Array.range cells).map (ReversibleLine.input machine.device x)
  for g in gates do
    let i := g.pos
    if hi : i<row.size then
      if hj : i+1<row.size then
        let table := (ReversibleLine.decode (machine.device.load false .blank) machine.device.tick g).table
        let pair := table (row[i],row[i+1])
        row := (row.set i pair.1).setIfInBounds (i+1) pair.2
      else throw (IO.userError "Right gate endpoint beyond the allocated line")
    else throw (IO.userError "Left gate endpoint beyond the allocated line")
  let some cell := row[0]? | throw (IO.userError "Missing origin")
  require (machine.device.read cell.value==expected) "Circuit output at the origin disagrees with the last bit"

def main : IO Unit := do
  diffusion
  rawDecision
  signedChain
  nativeCircuit [true,false] false 60 2740
  nativeCircuit [false,true] true 60 2740
  nativeCircuit [false,false,true] true 95 5810
  IO.println "Native last-bit circuit recovered both answers at length two with 2740 gates on 60 cells. The length-three control used 5810 gates on 95 cells."
