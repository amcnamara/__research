import PhysicalPnp.FoldedPulseWalkSearch
import PhysicalPnp.FoldedSATProbeFiles

/-! Exact, finite-time path counts. All full-horizon runs use a site table;
the first five ticks are compared to the separate recursive probability. -/
open PhysicalPnp FoldedSAT FoldedSAT.Pulse FoldedSAT.Pulse.Waiting

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def runFile (w : Word) (expected : ℕ) : IO Unit := do
  let board := RobustWitness.load w
  let n := board.names
  let size := 4^n
  let peakAt := (Array.range size).map (Sturm.reading board.source)
  let count := (peakAt.toList.filter id).length
  require (count==expected) "The initial site table disagrees with the known file verdict."
  let mut good := false
  for j in [:2*n+1] do
    let mass := (peakAt.map fun b => if b then 2^j else 1).toList.sum
    let captured := 2^j*count
    good := good || (decide (mass≤2*captured) && decide (mass<3*size))
  require (good==(count>0)) "The gain palette missed its calibrated stationary probability."
  let mut live := peakAt.map fun b => if b then 0 else 1
  let mut outcomes := 1
  for time in [:size^2+1] do
    let survived := live[size/2]!
    if time≤5 then
      require ((survived:ℚ)/outcomes==unseen board.source time (size/2)) "Path counts disagree with the recursive walk."
    if n>0 then
      require (16^(n-1)*(outcomes-survived)≤time*outcomes) "First passage from the center exceeded its bound."
    if time==size^2 then
      if count>0 then
        require (live.all fun a=> 4*a≤outcomes) "Worst-case success failed at the quadratic horizon."
      else
        require (live.all fun a=> a==outcomes) "A negative file produced a first hit."
    else
      live := (Array.range size).map fun i =>
        if peakAt[i]! then 0 else live[leftSite size i]!+live[rightSite size i]!
      outcomes := 2*outcomes

def main : IO Unit := do
  for n in List.range 4 do
    runFile (HistoryCNF.serialize (RobustWitness.guards n)) (2^n)
    match n with
    | 0 => runFile (HistoryCNF.serialize ([[]] : RobustWitness.Formula 0)) 0
    | k+1 =>
      let signs := List.ofFn (fun i : Fin (2^(k+1))=>fun j : Fin (k+1)=>i.val.testBit j.val)
      for s in signs do
        runFile (ProbeFiles.word s true) 1
        runFile (ProbeFiles.word s false) 0
  runFile [true] 0
  IO.println "All 34 files passed stationary, first-hit, and quadratic-horizon checks through 4,096 ticks."
