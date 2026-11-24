import PhysicalPnp.ClauseBalancedPadReadout
import PhysicalPnp.ClauseThermalTwin
import PhysicalPnp.ClauseThermalPinSharp
import PhysicalPnp.ClauseThermalPinReconstructionArray
import PhysicalPnp.ClauseThermalHiddenTripleSharp
import PhysicalPnp.ClauseThermalHiddenTripleScan
import PhysicalPnp.ClauseThermalPinCoverLarge
import PhysicalPnp.ClauseThermalHiddenCalibration
import PhysicalPnp.ClauseCubicGaugeControls
import PhysicalPnp.ClauseLinearWord
import PhysicalPnp.ClauseEvenPadWork

open PhysicalPnp

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def singleBlock : IO Unit := do
  let counts := [false,true].map (fun b => ((List.finRange 256).filter (fun idx =>
    ClauseRegularPad.block.eval (Fin.cases b (fun j : Fin 8=>idx.val.testBit j.val)))).length)
  check (counts==[27,24]) "Unexpected ground degeneracies on the two host sectors"
  let left := ClauseThermalTwin.localWeight (1/2:ℚ) false
  let right := ClauseThermalTwin.localWeight (1/2:ℚ) true
  check (left != right && (ClauseThermalTwin.factor (0:ℕ))==648)
    "The single-block or twin-block partition disagrees"
  IO.println s!"Single-block ground counts {counts}. At z=1/2 the two weights are {left} and {right}. Each twin sector has 648 ground extensions."

private def pairClamps : IO Unit := do
  for b in [false,true] do
    let f := ClauseThermalPinTomography.parityFile b
    let mut count := 0
    for mask in List.finRange 8 do
      let s := (Finset.univ : Finset (Fin 3)).filter (fun j=>mask.val.testBit j.val)
      if s.card≤2 then
        for m in List.finRange 8 do
          let a := fun j : Fin 3=>m.val.testBit j.val
          check (ClauseThermalPinTomography.observed f s a==1) "A two-port parity control disagrees"
          count := count+1
    let reading := ClauseThermalPinTomography.observed f Finset.univ (![true,false,false])
    check (reading==(if b then 0 else 1) && count==56) "The three-port reading disagrees"
    IO.println s!"SAT {b}, {count} checks across seven pin sets agreed at one. Pinning all three sites to 100 gave {reading}."

private def padding (b : Bool) : IO Unit := do
  let f := ClauseLinearWord.cube b
  let even := (ClauseEvenPad.report f).value
  let balanced := ClauseBalancedPad.formula f
  let regular := ClauseBalancedPad.regular f
  let l0 := SerializedCNFSize.length even
  let l1 := SerializedCNFSize.length balanced
  let l2 := SerializedCNFSize.length regular
  check (even.length==558 && l0==33535 && balanced.length==768 && l1==47485 &&
    regular.length==13284 && l2==1119993) "Padding clause counts or binary lengths disagree"
  let atPort := ClauseProductMean.mean balanced (ClauseThermalPort.pinned (ClauseBalancedPad.data f 0) b)
  check (atPort==96) "An actual host mean differs from 96"
  IO.println s!"SAT {b}, padded sizes {l0}, {l1}, {l2} bits. The occurrence-balanced file contains {balanced.length} clauses and its host reading is {atPort}."

private def reconstruction : IO Unit := do
  for b in [false,true] do
    let f := ClauseThermalPinTomography.parityFile b
    let noisy := fun s=>ClauseThermalPinReconstruction.reading f s + (if s.card%2==0 then 1/17 else -1/17)
    let bank := ClauseThermalPinReconstruction.ArrayDecoder.sample noisy
    let records := ClauseThermalPinReconstruction.ArrayDecoder.recover bank
    for m in List.finRange 8 do
      let x := fun j : Fin 3=>m.val.testBit j.val
      check (ClauseThermalPinReconstruction.energy records x==EqualityChainCut.violations f x)
        "Noisy three-pin data failed to reproduce the energy"
  IO.println "Recovered the exact energy on all 16 assignments of the paired files with alternating errors of one seventeenth."

private def hiddenTriples : IO Unit := do
  let triples := ClauseThermalHiddenTriple.labels 5
  let reader := ClauseThermalHiddenTriple.reader 5
  check (triples.length==10) "The five-host sample has the wrong number of hidden triples"
  for t in triples do
    for b in [false,true] do
      let file := ClauseThermalHiddenTriple.uniformFile t b
      let read := ClauseThermalHiddenTriple.measure t b
      check (file.length==3605 && reader.run read==b && (if b then reader.cost read≤10 else reader.cost read==10))
        "The three-pin reader gave the wrong verdict, file length or cost"
      check (file[248]?==some b && ClauseThermalHiddenTriple.scanVerdict file==b)
        "The indexed file bit or sequential sign reader disagrees"
      let broad := ClauseThermalHiddenTriple.PinCover.scan [ClauseThermalHiddenTriple.PinCover.allHosts 5]
      let measured := ClauseThermalHiddenTriple.PinCover.reading t b
      check (broad.run measured==b && broad.cost measured==1) "The five-host measurement disagrees"
      let blocks := ClauseThermalHiddenTriple.PinCover.fourBlocks (n:=5) (by decide)
      let four := ClauseThermalHiddenTriple.PinCover.scan blocks
      let readFour := ClauseThermalHiddenTriple.PinCover.reading t b
      check (four.run readFour==b && (if b then four.cost readFour≤4 else four.cost readFour==4))
        "A covering-design reader disagrees"
  IO.println "All 20 hidden-triple files had 3605 bits. Three-, four- and five-host pin limits took 10, 4 and 1 readings on every negative. Indexed bit 248 and the sequential scanner gave the same verdicts."

/-- Independently average over each sector of a physical nine-site block.
Combine conditional variances of the disjoint blocks, then average over the
eight host assignments of the hidden parity. -/
private def fluctuation : IO Unit := do
  let blockStats (host : Bool) : ℚ × ℚ := Id.run do
    let mut one : ℚ := 0
    let mut two : ℚ := 0
    for m in List.finRange 256 do
      let x := Fin.cases host (fun j : Fin 8 => m.val.testBit j.val)
      let e : ℚ := EqualityChainCut.violations ClauseRegularPad.block x
      one := one+e
      two := two+e^2
    return (one/256,two/256)
  let (m₀,s₀) := blockStats false
  let (m₁,s₁) := blockStats true
  let avg := (m₀+m₁)/2
  let var := (s₀+s₁)/2-avg^2
  let t : ClauseThermalHiddenTriple.Triple 100 :=
    ⟨{0,1,2}, Finset.mem_powersetCard_univ.mpr (by decide)⟩
  for b in [false,true] do
    let file := ClauseThermalHiddenTriple.uniformFile t b
    check (file.length==93017 && file[360]?==some b && ClauseThermalHiddenTriple.scanVerdict file==b)
      "The 100-host file or its public bit disagrees"
    let mut mu : ℚ := 0
    let mut moment : ℚ := 0
    for mask in List.finRange 8 do
      let host := fun j : Fin 3 => mask.val.testBit j.val
      let mut conditionalMean : ℚ := 97*avg + EqualityChainCut.violations (ClauseThermalPinTomography.parityFile b) host
      let mut conditionalVariance : ℚ := 97*var
      for j in List.finRange 3 do
        let (m,s) := if host j then (m₁,s₁) else (m₀,s₀)
        conditionalMean := conditionalMean+m
        conditionalVariance := conditionalVariance+s-m^2
      mu := mu + conditionalMean/8
      moment := moment + (conditionalVariance+conditionalMean^2)/8
    check (mu==151 && moment-mu^2==(if b then 76 else 75))
      "The independently assembled unpinned energy moments disagree"
    IO.println s!"100 hosts, SAT {b}, mean {mu}, variance {moment-mu^2}, second moment {moment}. Bit 360 and the tape scan agree on the {file.length}-bit file."

private def minimizeMeasured : IO Unit := do
  let controls : List (String × LocalReferenceSpin.Formula 3 × Option Int) := [
    ("signed cubic", ClauseCubicGauge.Controls.mixed, some 0),
    ("conflicting unit", ClauseCubicGauge.Controls.conflicting, some 8),
    ("three-bit parity", ClauseWalsh.xorThree true, none),
    ("positive OR", ClauseCubicGauge.Controls.positiveOr, none)]
  for (name,f,expected) in controls do
    let withError := fun s => ClauseThermalPinReconstruction.reading f s + (if s.card%2==0 then 1/17 else -1/17)
    let bank := ClauseThermalPinReconstruction.ArrayDecoder.sample withError
    let measured := ClauseCubicGauge.optimizeBank bank
    let publicResult := ClauseCubicGauge.optimize f
    check (measured.map (·.score)==expected && publicResult.map (·.score)==expected)
      "The measured and public cubic optimizer controls disagree"
    match measured with
    | none => IO.println s!"{name} has no admissible coordinate orientation."
    | some r =>
      let e := EqualityChainCut.violations f (fun j => r.assignment[j])
      check (r.score==8*(e:Int) && (name != "signed cubic" || r.assignment.toList==[true,false,true]))
        "The returned assignment does not attain the reported score"
      IO.println s!"{name} produced {r.assignment.toList} with {e} violations."

def main : IO Unit := do
  singleBlock
  pairClamps
  reconstruction
  hiddenTriples
  fluctuation
  minimizeMeasured
  padding false
  padding true
