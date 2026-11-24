import PhysicalPnp.TourSwitchRawChartWork
import PhysicalPnp.TourSwitchLayerCountsRaw
import PhysicalPnp.TourSwitchDetControl
import PhysicalPnp.TourSwitchParityChannel
import PhysicalPnp.TourSwitchRegularizationRaw
import PhysicalPnp.TourSwitchLaneIndex
import PhysicalPnp.TourSwitchLaneRoundTrips
import PhysicalPnp.TourSwitchLaneWholeFile
import PhysicalPnp.TourSwitchCutFactors

/-! Exhaust the small row files with an independent cyclic-order test. Then
scramble actual three-lane instances and exercise the raw reader on both a
yes file and a no file whose cover families are too large to enumerate here. -/
namespace TourReaderChecks

open PhysicalPnp
open TourSwitchChart (Size Raw)
open TourSwitchThree (Vertex Local)

private def ensure (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def pairs (n row : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun a => ((List.range n).filterMap fun b =>
    if a≠row ∧ b≠row ∧ a<b then some (a,b) else none)

def rowFiles (n : ℕ) : List ℕ → List (List (ℕ × ℕ))
  | [] => [[]]
  | i::is =>
    let tails := rowFiles n is
    (pairs n i).flatMap fun pair => tails.map (pair :: ·)

def allowed (rows : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  (rows[i]?).any (fun pair => j == pair.1 || j == pair.2)

def orbit (out : Array ℕ) (steps : ℕ) := (List.range steps).foldl
  (fun (state : ℕ × List ℕ) _ => (out[state.1]?.getD out.size,state.1 :: state.2)) (0,[])

def validate (bits : List Bool) (n : ℕ) (out : List ℕ) : Bool :=
  let (finish,visited) := orbit out.toArray n
  out.length==n && finish==0 && visited.Nodup &&
    ((List.range n).all fun i => (out[i]?).any fun j => j<n && bits[i*n+j]?.getD false)

def small (n : ℕ) : IO (ℕ × ℕ × ℕ) := do
  let orders := (List.range (n-1)).map (·+1) |>.permutations.map (0 :: ·)
  let mut regular := 0
  let mut yes := 0
  let files := rowFiles n (List.range n)
  for rows in files do
    let colOK := (List.range n).all fun j => ((List.range n).filter fun i => allowed rows i j).length == 2
    let expected := colOK && orders.any fun order =>
      (order.zip (order.drop 1 ++ [0])).all fun pair => allowed rows pair.1 pair.2
    let bits := TourSwitchWord.encode (fun i j : Fin n => allowed rows i.val j.val)
    let out := TourSwitchRawChart.solve bits
    ensure (out.isSome==expected) s!"brute vertex-order disagreement at {rows}"
    if let some w := out then ensure (validate bits n w) s!"incorrect tour at {rows}"
    if colOK then regular := regular+1
    if expected then yes := yes+1
  return (files.length,regular,yes)

def labels (m : ℕ) : Raw m ≃ Vertex m :=
  let last : Raw m := ⟨Size m-1,by unfold Size; omega⟩
  (Equiv.swap 0 last).trans (TourSwitchChart.number m).symm

def ring (m : ℕ) (minus : Bool) : TourSwitchParse.Matrix (Size m) :=
  let f := if minus then TourSwitchLayerCounts.negative m else TourSwitchLayerCounts.positive m
  let e := labels m
  fun i j => TourSwitchThree.edge f (e i) (e j)

def checkRing (m : ℕ) (minus : Bool) (emit : Bool) : IO Unit := do
  let A := ring m minus
  let bits := TourSwitchWord.encode A
  let probe := TourSwitchRawChart.probeReport bits
  let some answer := probe.value | throw (IO.userError "raw ring was missed")
  ensure (answer.isSome == !minus) s!"wrong ring decision {m} {minus}"
  ensure (probe.work≤TourSwitchRawChart.probeBound bits.length m) "chart work exceeds bound"
  if let some out := answer then ensure (validate bits (Size m) out) "invalid relabeled ring tour"
  if emit then
    let some (some table) := TourSwitchRawChart.attempt m bits | throw (IO.userError "missing SAT writer input")
    let sat := TourSwitchSAT.file A
    let written := TourSwitchSAT.write sat table 0
    ensure (TourSwitchSAT.acceptsMask sat written.value) "raw SAT mask declined"
    IO.println s!"SAT word {sat.length} bits, accepted mask {written.value.length} bits"
  IO.println s!"{m+1} layers, {bits.length} bits, {2^(m+1)} covers, tour {answer.isSome}, indexed charge {probe.work}"

def checkCharts : IO Unit := do
  let names : List (Equiv.Perm (Fin 6)) := [1,Equiv.swap 0 5,Equiv.swap 2 4 * finRotate 6]
  let paths := ((List.range 5).map (·+1)).permutations.map (0 :: ·)
  let mut positive := 0
  for left in TourSwitchChart.options do
    for right in TourSwitchChart.options do
      let f (i : Fin 2) : Local := if i=0 then left else right
      for rename in names do
        let e := rename.trans (TourSwitchChart.number 1).symm
        let A (i j : Fin 6) := TourSwitchThree.edge f (e i) (e j)
        let w := TourSwitchWord.encode A
        let graph := w.toArray
        let existsTour := paths.any fun route => (route.zip (route.drop 1++[0])).all
          fun edge => graph[edge.1*6+edge.2]?.getD false
        let some answer := TourSwitchRawChart.probe w | throw (IO.userError "chart recognition missed a ring")
        ensure (answer.isSome==existsTour) "chart disagrees with permutation search"
        if let some out := answer then ensure (validate w 6 out) "chart returned a split cover"
        let damaged := (true :: w.tail)
        ensure (TourSwitchRawChart.solve damaged).isNone "illegal loop survived raw validation"
        if existsTour then positive := positive+1
  ensure (positive==54) "unexpected chart case split"
  IO.println "108 relabeled rings agreed with vertex-order search, 54 positive and 54 negative. All 108 single-edge corruptions rejected."

def checkContractions : IO Unit := do
  let mut yes := 0
  for mask in List.range 512 do
    let A (i j : Fin 3) := mask.testBit (i.val*3+j.val)
    let source := (List.finRange 3).all (fun i => !A i i) &&
      ((A 0 1 && A 1 2 && A 2 0) || (A 0 2 && A 2 1 && A 1 0))
    let target := TourSwitchRegularization.reduceWord (TourSwitchWord.encode A)
    let n := TourSwitchWord.side target.length
    ensure (target.length≤25 && (TourSwitchParse.parse n target).isSome) "contraction produced an irregular word"
    ensure ((TourSwitchRawChart.solve target).isSome==source) "forced-edge contraction changed the verdict"
    if source then yes := yes+1
  let triangle (i j : Fin 3) := decide (i ≠ j)
  let bits := TourSwitchWord.encode triangle
  let some (some table) := TourSwitchRawChart.attempt 0 bits | throw (IO.userError "triangle reader failed")
  let sat := TourSwitchSAT.file triangle
  let flags := (TourSwitchSAT.write sat table 0).value
  ensure (BinarySATVerifier.accepts sat flags && TourSwitchSAT.acceptsMask sat flags)
    "the two implementations of the SAT verifier disagreed"
  IO.println s!"512 source words contracted to regular boards, {yes} positive."

def checkAddressable : IO Unit := do
  for mask in List.range 32 do
    let bits (i : Fin 5) := mask.testBit i.val
    let p := TourSwitchLaneIndex.sender (m := 4) bits
    let left := TourSwitchLaneChannel.half 0 p
    for i in List.finRange 5 do
      let r := TourSwitchLaneIndex.suffix (m := 4) i
      let scan := TourSwitchLaneChannel.scan 15 left (TourSwitchLaneChannel.half 1 r)
      ensure (scan.value == !bits i) "suffix failed to read the selected prefix bit"
    for mask₂ in List.range 32 do
      let other (i : Fin 5) := mask₂.testBit i.val
      let right := TourSwitchLaneChannel.half 1 (TourSwitchLaneIndex.receiver (m := 4) other)
      let expected := (List.finRange 5).all fun i => !bits i || !other i
      let report := TourSwitchLaneRoundTrips.packetReader 14 4 (by decide) left right
      ensure (report == (expected,30)) s!"packet reader disagrees with set disjointness at {mask}, {mask₂}"
  IO.println "All 160 address queries on 15 lanes recovered the selected bit."
  IO.println "All 1,024 pairs of five-bit sets agreed with 30 four-bit transmissions on 15 lanes."
  let first := TourSwitchLaneChannel.half 0 (1 : Equiv.Perm (Fin 100))
  for (r,expected) in [(finRotate 100,true),(1,false)] do
    let right := TourSwitchLaneChannel.half 1 r
    let report := TourSwitchLaneRoundTrips.packetReader 99 7 (by decide) first right
    ensure (report == (expected,200)) "100-lane packet count or tour decision is wrong"
    let single := TourSwitchLaneWholeFile.report (first ++ right)
    ensure (single.value == expected && single.work ≤ 64*(40000+1)) "100-lane whole-file reader failed"
  IO.println "Both 100-lane controls used 200 seven-bit transmissions."

def checkTapeCuts : IO Unit := do
  let mut checked := 0
  for m in [0,1] do
    let b := m+1
    for u in List.range (2^b) do
      let x (i : Fin b) := u.testBit i.val
      for v in List.range (2^b) do
        let y (i : Fin b) := v.testBit i.val
        let w := TourSwitchLaneGap.input x y
        ensure (w.length == 144*b^2) "wrong length on spaced adjacency file"
        let expected := (List.finRange b).all fun i => !x i || !y i
        let answer := TourSwitchLaneWholeFile.report w
        ensure (answer.value == expected && answer.work ≤ 64*(w.length+1)) "whole-file decision or cost disagrees"
        for j in List.range' (60*b^2+1) (12*b^2) do
          let west := TourSwitchLaneGap.leftPart j x
          let east := TourSwitchLaneGap.rightPart j y
          ensure (west.length == j && west ++ east == w) "a separating cut changed the actual graph"
          checked := checked+1
  ensure (checked==816) "incomplete tape-cut census"
  IO.println s!"Reconstructed the original raw word on all {checked} mask-pair and tape-cut combinations."

def checkColorParity : IO Unit := do
  let mut checked := 0
  let mut positive := 0
  for table in (List.range 4).permutations do
    let dest := table.toArray
    let w := TourSwitchWord.encode (fun i j : Fin 4 => decide (dest[i.val]? = some j.val))
    let (last,visited) := orbit dest 4
    let tour := last == 0 && visited.Nodup
    for cut in List.range 17 do
      let left := w.take cut
      let right := w.drop cut
      let parity := (List.range 8).foldl (fun total mask =>
        let color (i : Fin 3) := mask.testBit i.val
        let a := TourSwitchCutFactors.leftFactor cut left color
        let b := TourSwitchCutFactors.rightFactor cut right color
        total ^^ decide (a*b=1)) false
      ensure (parity==tour) s!"root-fixed cut parity disagrees on {table} at {cut}"
      checked := checked+1
      if parity then positive := positive+1
  ensure (checked==408 && positive==102) "incomplete permutation and cut census"
  IO.println "Root-fixed coloring parity agreed with orbit tracing at all 408 four-vertex file splits."

def checks : IO Unit := do
  let results ← [3,4,5].mapM small
  ensure (results==[(1,1,1),(81,9,9),(7776,216,156)]) s!"unexpected census {results}"
  IO.println s!"(row files, regular, yes) at sizes 3 through 5: {results}"
  for word in [[],[true],[false,true],List.replicate 16 false,List.replicate 16 true] do
    ensure (TourSwitchRawChart.solve word).isNone "malformed/irregular file accepted"
  ensure (TourSwitchRawChart.solve (TourSwitchWord.encode TourSwitchDet.Control.board)).isNone
    "correlated five-vertex control accepted"
  checkCharts
  checkContractions
  checkAddressable
  checkTapeCuts
  checkColorParity
  for m in [1,2,7,32] do
    for minus in [false,true] do checkRing m minus (m==1 && !minus)

end TourReaderChecks

def main : IO Unit := TourReaderChecks.checks
