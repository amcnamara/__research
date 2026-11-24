import PhysicalPnp.ClauseTwoTerminalReplicaInformation
import PhysicalPnp.ClauseSyndromeReplicaPrecision
import PhysicalPnp.ClauseTwoTerminalReplicaColorCSP

/-! An independent integer-mask transfer table for every possible target.
It reads neither the Walsh transform nor the difference recurrence when
generating the physical count at a replica level. -/
namespace CheckReplicaMeters

open PhysicalPnp ClauseSyndrome Replica

private def sites (r mask : ℕ) : Signal r := Finset.univ.filter fun i=>mask.testBit i.val

private def histogram (r : ℕ) (pairs : List (ℕ×ℕ)) (k : ℕ) : Array ℕ := Id.run do
  let labels:=Array.range (2^r)
  let mut counts:=labels.map fun i=>if i=0 then 1 else 0
  for _ in [:k] do
    for (left,right) in pairs do
      let old:=counts
      counts:=labels.map fun i=>old[i]!+old[i ^^^ left]!+old[i ^^^ right]!
  return counts

private def inspect (r : ℕ) (pairs : List (ℕ×ℕ)) : IO Unit := do
  let m:=pairs.length
  let cs : List (Cell r):=pairs.map fun (a,b)=>⟨sites r a,sites r b⟩
  let wanted:=(Recovery.levels m ++ Meter.schedule m).eraseDups
  let readings:=wanted.map fun k=>(k,histogram r pairs k)
  for t in [:2^r] do
    let base:=count cs (sites r t)
    let read (k : ℕ) := ((readings.lookup k).getD #[])[t]!
    let scaled:=Recovery.score m (fun k=>(read k:ℤ))
    unless scaled==(Recovery.nodes m).prod*base do throw (IO.userError "difference table")
    unless Meter.recover m (fun p=>read p%p)==base do throw (IO.userError "Chinese remainder reading")
    unless Meter.detect m (fun p=>read p%p != 0)==(base != 0) do throw (IO.userError "one-bit decision")
    for p in Meter.schedule m do
      unless read p%p==base%p do throw (IO.userError "prime residue")
  IO.println s!"{m} switches, {2^r} targets and {wanted.length} replica levels agreed."

private def fileCount (w : Word) : ℕ := Id.run do
  let some P:=ClauseTwoTerminal.Codec.parse w | return 0
  let edge (i j : Fin P.width) := (2^i.val:ℕ) ^^^ 2^j.val
  let pairs:=P.switches.map fun c=>(edge c.left.src c.left.dst,edge c.right.src c.right.dst)
  return (histogram P.width pairs 1)[edge P.source P.sink]!

open ClauseTwoTerminal.ReplicaFiles in
private def raw (x : Word) (expected : ℕ) : IO Unit := do
  let readings:=(Pulse.queries x).map fun (p,w)=>((p,w),fileCount w)
  unless readings.all (fun q=>q.2>0) do throw (IO.userError "promised raw query has zero volume")
  let residue (p : ℕ) (w : Word) := ((readings.lookup (p,w)).getD 0)%p
  let bit (p : ℕ) (w : Word) := residue p w != 0
  unless Pulse.reconstruct x residue == expected && DataMeter.decode x residue == expected &&
      Pulse.yes x bit == (expected != 0) &&
      DataMeter.verdict x bit == (expected != 0) do throw (IO.userError "raw modular reconstruction")
  IO.println s!"{expected} models, {readings.length} switch-based primes, source primes {DataMeter.schedule x}."

private def colors (es : List (Fin r × Fin r × Fin r)) (expected : ℕ) : IO Unit := do
  let mixed (word : ℕ) (e : Fin r × Fin r × Fin r) :=
    (word.testBit e.1.val != word.testBit e.2.1.val) || (word.testBit e.2.1.val != word.testBit e.2.2.val)
  let good:=(List.range (2^r)).countP fun w=>es.all (mixed w)
  let actual:=fileCount (ClauseTwoTerminal.ReplicaColor.file es)
  unless good==expected && 0<actual && (2^r*actual)%3==good%3 do
    throw (IO.userError "public coloring panel")
  let labels:=Array.range (2^r)
  let mut ways:=labels.map fun i=>if i=0 then 1 else 0
  for (u,v,w) in es do
    let old:=ways
    let a:ℕ:=2^u.val
    let b:ℕ:=2^v.val
    let c:ℕ:=2^w.val
    ways:=labels.map fun t=>old[t ^^^ a ^^^ b]!+old[t ^^^ b ^^^ c]!+old[t ^^^ a ^^^ c]!
  let sign:=if es.length%2==0 then 1 else 2
  unless (sign*2^r*ways[0]!)%3==good%3 do throw (IO.userError "even pair choices")
  IO.println s!"{r} sites and {es.length} triples gave {good} proper colorings, {actual} successful switch tapes."

open ClauseTwoTerminal.ReplicaFiles in
private def threshold : IO Unit := do
  for (side,want) in [(true,15),(false,0)] do
    let x:=Blind.Budget.word [3,5] side
    let some p:=SpectralRawFormula.parse x | throw (IO.userError "threshold source")
    let found:=(List.range (2^p.names.length)).countP fun w=>p.formula.eval fun i=>w.testBit i.val
    unless x.length==93 && p.names.length==4 && found==want && DataMeter.schedule x==[3,5,7] do
      throw (IO.userError "four-variable collision or prime cutoff")
    IO.println s!"The 93-bit control had {found} models and four original variables."

private def pathInputs : IO Unit := do
  let vs:=List.finRange 3
  let triples:=vs.flatMap fun u=>vs.flatMap fun v=>vs.map fun w=>(u,v,w)
  let cases:=[]::(triples.map ([·]) ++ triples.flatMap fun e=>triples.map fun f=>[e,f])
  for es in cases do
    let word:=ClauseTwoTerminal.ReplicaColor.CSP.emit es
    let some panel:=ClauseTwoTerminal.Codec.parse word | throw (IO.userError "normalized constraint file")
    let good:=(List.range 8).countP fun n=>es.all (fun e=>Color.mixed e (fun i=>n.testBit i.val))
    unless panel.proper && (8*fileCount word)%3==good%3 do throw (IO.userError "repeated input coordinates")
  IO.println s!"All {cases.length} ordered constraint lists on three vertices normalized to proper panels."

def main : IO Unit := do
  for (r,ps) in ([(0,[]),(1,[(0,0),(1,1)]),(3,[(3,6)]),(4,[(3,12)]),
      (4,[(3,6),(5,10),(3,12)]),(5,[(3,12),(12,24),(17,6),(9,10)])] : List (ℕ × List (ℕ×ℕ))) do
    inspect r ps
  let one : List (ℕ×ℕ) := [(3,6)]
  let b3:=histogram 3 one 3
  let b5:=histogram 3 one 5
  unless (b3[3]!,b5[3]!,b3[5]!,b5[5]!)==(7,61,6,60) do throw (IO.userError "two-terminal control")
  IO.println "Three and five copies gave 7 and 61 on the reachable edge, 6 and 60 on the missing edge."
  raw (BinarySATRaw.code []) 1
  raw [] 0
  raw (BinarySATRaw.code [[]]) 0
  raw (BinarySATRaw.code [[([],true)]]) 1
  let positive := BinarySATRaw.code [[([],true),([],false)]]
  let schedule:=ClauseTwoTerminal.ReplicaFiles.DataMeter.schedule positive
  unless schedule==[3] do throw (IO.userError "single original variable")
  let p:=schedule.headD 0
  let w:=ClauseTwoTerminal.ReplicaFiles.file positive p
  unless fileCount w%p != 0 do throw (IO.userError "two models survive the three-copy test")
  colors (r:=0) [] 1
  colors (r:=3) [(0,1,2)] 6
  colors (r:=4) [(0,1,2),(0,1,3)] 10
  colors (r:=3) [(0,1,0)] 4
  colors (r:=7) [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)] 0
  threshold
  pathInputs

end CheckReplicaMeters

def main := CheckReplicaMeters.main
