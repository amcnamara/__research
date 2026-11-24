import PhysicalPnp.GridWitnessOrderChannel
import PhysicalPnp.TourSwitchPairedChannel
import PhysicalPnp.TourSwitchFullFrontier
import PhysicalPnp.TourSwitchPairedDiscoveryReader
import PhysicalPnp.TourSwitchHybridWork
import PhysicalPnp.TourSwitchOddRing
import PhysicalPnp.TourSwitchTranslationHybrid

/-! Evaluate original files, masks and graph-reader orders. Compute small
grid cut ranks by independent bit-packed elimination on the complete matrix. -/
namespace OrderLimitChecks
open PhysicalPnp

private def ensure (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

private def gridOK (k bits : ℕ) := (List.range k).all fun r=>(List.range k).all fun c=>
  let i:=r*k+c
  !(bits.testBit i && ((c+1<k && bits.testBit (i+1)) || (r+1<k && bits.testBit (i+k))))

private def place (owned : List ℕ) (mask : ℕ) : ℕ :=
  owned.zipIdx.foldl (fun v (j,i)=>if mask.testBit i then v ||| (1 <<< j) else v) 0

private def numericRank (accepts : Array Bool) (west : List ℕ) : ℕ := Id.run do
  let east := (List.range 16).filter (fun i=>!west.contains i)
  let later := ((List.range (2^east.length)).map (place east)).zipIdx
  let mut bank : Array (ℕ×ℕ) := #[]
  for i in [:2^west.length] do
    let first := place west i
    let row := later.foldl (fun r (suffix,j)=>if accepts[first ||| suffix]?.getD false then r ||| (1 <<< j) else r) 0
    let residual := bank.foldl (fun v (pivot,kept)=>if v.testBit pivot then v ^^^ kept else v) row
    if residual>0 then bank := bank.push (residual.log2,residual)
  return bank.size

private def grids : IO Unit := do
  let mut assignments := 0
  for k in [:4] do
    let file := GridWitnessOrder.file k
    for bits in [:2^(k*k)] do
      let a (s : GridWitnessOrder.Site k) := bits.testBit (s.1.val*k+s.2.val)
      let actual := BinarySATVerifier.accepts file (GridWitnessOrder.nativeMask a)
      ensure (actual==gridOK k bits) "native masks and direct adjacent-pair check disagree"
      assignments:=assignments+1
  for k in [0,1,2,3,4,8] do
    let w := GridWitnessOrder.file k
    let mask := VerifierMaskSlots.slots .top w
    ensure (mask==GridWitnessOrder.nativeMask (k:=k) (fun _=>false) && BinarySATVerifier.accepts w mask)
      "a mask emitted by the tape writer was rejected"
  let table := ((List.range 65536).map (gridOK 4)).toArray
  let row := List.range 8
  let col := (List.range 16).filter (fun v=>v%4<2)
  let chess := (List.range 16).filter (fun v=>(v/4+v%4)%2==0)
  let irregular := [0,1,3,4,7,10,12,13]
  let ranks := [row,col,chess,irregular].map (numericRank table)
  ensure (ranks==[8,8,42,24]) "grid cut rank calibration failed"
  IO.println s!"{assignments} complete grid assignments agree with the native verifier. The four 4×4 midpoint ranks are {ranks}."

private def channels : IO Unit := do
  let pattern (x : ℕ) : TourSwitchPaired.Pattern 1 := (fun i=>x.testBit (2*i.val),fun i=>x.testBit (2*i.val+1))
  let mut census := #[]
  for cut in [:5] do
    let layout := TourSwitchPaired.pairedOrder 1 cut
    let rows := (List.range 16).map (fun l=>(List.range 16).map (fun r=>decide (layout.ok (pattern l) (pattern r))))
    let count := rows.toFinset.card
    ensure (count==TourSwitchPairedChannel.messages layout) "message count and distinct observable suffix rows differ"
    census:=census.push count
  ensure (census==#[1,2,2,3,2]) "the locally rejecting state was lost"
  IO.println s!"The five interleaved cuts on two pairs require {census} distinguishable messages."

private def checkTour (w : Word) (out : List ℕ) : Bool := Id.run do
  let n := out.length
  if n*n≠w.length || n==0 then return false
  let file := w.toArray
  let next := out.toArray
  let mut seen := Array.replicate n false
  let mut i := 0
  for _ in [:n] do
    let some j := next[i]? | return false
    if seen[i]?.getD true || j≥n || !file[i*n+j]?.getD false then return false
    seen:=seen.set! i true
    i:=j
  return i==0

private def discovered : IO Unit := do
  for m in [0,1,3,7] do
    let e := TourSwitchPaired.Geometry.labels m
    let last := Fin.last (TourSwitchPaired.Geometry.lastIndex m)
    let shuffled := (Equiv.swap 0 last).trans e
    let w := TourSwitchWord.encode (TourSwitchPaired.matrix shuffled)
    let proposal := TourSwitchPairedDiscovery.report w
    let width := TourSwitchFrontier.widthAt proposal.value (TourSwitchWord.side w.length) w
    ensure (proposal.value.isSome && width≤7) "raw shuffled chart discovery did not find the narrow order"
    if m==0 then
      let some out := (TourSwitchPairedDiscovery.read w).value | throw (IO.userError "shuffled graph had no witness")
      ensure (checkTour w out) "shuffled tour verification failed"
    IO.println s!"{m+1} shuffled pairs, discovered width {width}, charged discovery steps {proposal.steps}."

private def circulants : IO Unit := do
  for m in [0,1,3,7,15] do
    let v:=TourSwitchFullFrontier.count m
    for yes in [false,true] do
      let w:=TourSwitchFullFrontier.word m yes
      let some p := (TourSwitchHybrid.measure w).value | throw (IO.userError "regular circulant was missed")
      ensure (p.long==1 && p.frontier==v-1 && !p.useFrontier) "one-switch hybrid chose the exponential table"
      let got := TourSwitchHybrid.solve w
      ensure (got.isSome==yes) "wrong circulant decision"
      if let some out := got then ensure (checkTour w out) "invalid numeric circulant output"
    IO.println s!"Both {v}-vertex circulants gave one long switch and full color width {v-1}."

private def oddRings : IO Unit := do
  for m in [0,1,2] do
    let s:=TourSwitchOddRing.side m
    for yes in [false,true] do
      let w:=TourSwitchOddRing.word m yes
      let some p := (TourSwitchHybrid.measure w).value | throw (IO.userError "wide odd ring was missed")
      ensure (p.long==s && p.frontier≥3*s-1 && p.exponent==s) "hybrid missed a wide odd ring"
      let answer:=TourSwitchHybrid.solve w
      ensure (answer.isSome==yes) "sign-controlled graph got the wrong decision"
      if let some out:=answer then ensure (checkTour w out) "invalid odd-ring witness"
    IO.println s!"Both {s}×{s} odd rings have a hybrid exponent of {s}."

private def directSix (w : Word) : Bool :=
  let raw := w.toArray
  ((List.range 5).map (·+1)).permutations.any fun middle =>
    ((0::middle).zip (middle++[0])).all fun (i,j)=>raw[i*6+j]?.getD false

private def affineFiles : IO Unit := do
  let layers := TourSwitchTranslation.candidates 2
  let mut positives := 0
  for a in layers do
    for b in layers do
      let w := TourSwitchTranslation.word (fun i : Fin 2=>if i=0 then a else b)
      let some out := TourSwitchTranslation.read w | throw (IO.userError "a signed six-vertex graph was missed")
      let brute := directSix w
      ensure (out.isSome==brute) "signed chart disagreed with exhaustive tour orders"
      if let some p:=out then
        ensure (checkTour w p) "six-vertex residue witness was invalid"
        positives:=positives+1
  ensure ((TourSwitchTranslation.read [true,false]).isNone) "a nonsquare word acquired a chart"
  IO.println s!"All {layers.length^2} signed two-layer files agree with exhaustive six-vertex tour orders, including {positives} positive parameter choices."
  for m in [0,1,2] do
    let s:=TourSwitchOddRing.side m
    for yes in [false,true] do
      let w:=TourSwitchTranslation.word (TourSwitchTranslation.matched m yes)
      let some p:= (TourSwitchHybrid.measure w).value | throw (IO.userError "signed file did not parse")
      ensure (p.long==s && p.frontier≥3*s-1) "signed file did not force the expected generic widths"
      let some out:= (TourSwitchTranslation.rawReport w).value | throw (IO.userError "matched signed chart was missed")
      ensure (out.isSome==yes) "residue history gave the wrong matched decision"
      if let some candidate:=out then ensure (checkTour w candidate) "matched residue witness was invalid"
      let general:=TourSwitchTranslationHybrid.solve w
      ensure (general.isSome==yes) "general reader with chart recognition missed the matched verdict"
      if let some candidate:=general then ensure (checkTour w candidate) "checked chart returned an invalid successor"
    IO.println s!"The chart reader recovered both verdicts on the same {s^4}-bit words with {s} long switches."

private def fallback : IO Unit := do
  ensure ((TourSwitchTranslation.read [true]).join.isSome && (TourSwitchTranslationHybrid.solve [true]).isNone)
    "a degree-one chart tour passed the two-regular guard"
  let p:=(Equiv.swap (0 : Fin 5) 1).permCongr (finRotate 5)
  let q:=p*p
  let w:=TourSwitchWord.encode (fun i j=>decide (j=p i ∨ j=q i))
  ensure ((TourSwitchTranslation.read w).isNone) "the fallback test unexpectedly fitted a chart"
  let some tour:=TourSwitchTranslationHybrid.solve w | throw (IO.userError "fallback missed a five-vertex tour")
  ensure (checkTour w tour) "fallback returned an invalid tour"

end OrderLimitChecks

def main : IO Unit := do
  OrderLimitChecks.grids
  OrderLimitChecks.channels
  OrderLimitChecks.discovered
  OrderLimitChecks.circulants
  OrderLimitChecks.oddRings
  OrderLimitChecks.affineFiles
  OrderLimitChecks.fallback
