import PhysicalPnp.TourSwitchPairedLinear
import PhysicalPnp.TourSwitchPairedOrderRaw
import PhysicalPnp.TourSwitchPairedPrunedRaw
import PhysicalPnp.TourSwitchDetControl

/-! On graph tests, trace the returned numeric successor table against the
original bits. For six vertices also enumerate the cyclic orders directly.
On the field tests use an independent two-bit integer implementation. -/
namespace WeightedTourChecks
open PhysicalPnp

private def ensure (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

private def cyclic (next : Array ℕ) : Bool := Id.run do
  let mut seen := #[]
  let mut v := 0
  for _ in [:next.size] do
    if seen.contains v then return false
    seen := seen.push v
    v := next[v]?.getD next.size
  return next.size>0 && v==0

private def along (file : Array Bool) (n : ℕ) (next : Array ℕ) : Bool :=
  next.size==n && (List.range n).all fun i =>
    (next[i]?).any (fun j=>j<n && file[i*n+j]?.getD false)

private def routes (n : ℕ) := ((List.range (n-1)).map (·+1)).permutations.map fun tail=>
  let path := 0 :: tail
  (path.zip (path.drop 1++[0])).map (fun (i,j)=>i*n+j)

private def brute (paths : List (List ℕ)) (file : Array Bool) :=
  paths.any (fun path=>path.all (fun k=>file[k]?.getD false))

private def covers : IO Unit := do
  let mut tested := 0
  for m in [:5] do
    let b := m+1
    let n := TourSwitchPaired.Size m
    let file := (TourSwitchPaired.word m).toArray
    let mut yes := 0
    for x in [:2^b] do
      for y in [:2^b] do
        let marks : TourSwitchPaired.Pattern m := (fun i=>x.testBit i.val, fun i=>y.testBit i.val)
        let next := (List.ofFn fun i=>(TourSwitchPaired.successor (TourSwitchPaired.number m).symm marks i).val).toArray
        ensure (along file n next) "paired switch left its input row"
        let clear := (x &&& y)==0
        ensure (cyclic next == clear) "paired cycle differs from disjointness"
        let use := fun (k : TourSwitchWeights.Paired.Key m)=>TourSwitchPaired.choice marks k.1 k.2
        let result := (TourSwitchBasis.follow TourSwitchPairedLinear.seed
          (TourSwitchPairedLinear.layers (fun _ : TourSwitchWeights.Paired.Key m=>false))
          (TourSwitchPairedLinear.bits use)).map (TourSwitchBasis.dot TourSwitchPairedLinear.seed)
        ensure ((result==some 1)==clear && result.isSome) "two-coordinate output differs from traced cycle"
        if clear then yes := yes+1
        tested := tested+1
    ensure (yes==3^b) "wrong number of distinct tour settings"
  IO.println s!"{tested} paired covers through five blocks agree with direct tracing and the two-coordinate reader."

private def field (mask : ℕ) : TourSwitchBasis.Operator 2 :=
  Vector.ofFn (fun i=>Vector.ofFn (fun j=>if mask.testBit (2*i.val+j.val) then 1 else 0))

private def vec (v : ℕ) : TourSwitchBasis.Vec 2 := Vector.ofFn fun i=>if v.testBit i.val then 1 else 0

private def intRow (r v : ℕ) := (r.testBit 0 && v.testBit 0) ^^ (r.testBit 1 && v.testBit 1)

private def intStep (mask v : ℕ) :=
  (intRow mask v).toNat + 2*(intRow (mask/4) v).toNat

private def integerRead (ops : List (ℕ×ℕ)) (seed out : ℕ) (flags : List Bool) : Bool :=
  flags.length==ops.length && intRow out ((ops.zip flags).foldl
    (fun v (pair,b)=>intStep (if b then pair.2 else pair.1) v) seed)

private def basis : IO Unit := do
  let flags := (List.range 8).map (fun t=>(List.range 3).map t.testBit)
  let mut checked := 0
  for a in [:16] do
    for b in [:16] do
      let ops := [(a,b),((a+3*b+1)%16,(b+7)%16),((a*b+2)%16,(b+5*a)%16)]
      let program : List (TourSwitchBasis.Layer 2) := ops.map fun (c,d)=>
        let off := field c
        let on := field d
        fun pick=>if pick then on else off
      for seed in [:4] do
        for out in [:4] do
          let expected := flags.any (integerRead ops seed out)
          let got := TourSwitchBasis.solve (vec seed) program (vec out)
          ensure (got.isSome==expected) "elimination lost or invented a nonzero path"
          if let some word := got then
            ensure (integerRead ops seed out word) "elimination returned another path's flags"
          checked := checked+1
  IO.println s!"{checked} matrix programs and endpoints agree with independent exhaustive flag search."

private def checkGeneral (bits : Word) (n : ℕ) (expected : Bool) : IO Unit := do
  let found := TourSwitchFrontier.solve bits
  ensure (found.isSome==expected) "general frontier reader disagrees with original-file oracle"
  if let some next := found then
    ensure (along bits.toArray n next.toArray && cyclic next.toArray) "frontier output fails independent verifier"

private def general : IO Unit := do
  let tri := TourSwitchWord.encode (fun i j : Fin 3=>decide (i≠j))
  checkGeneral tri 3 true
  ensure (TourSwitchFrontier.solveWith (some [99]) tri == TourSwitchFrontier.solve tri) "invalid order changed answer"
  checkGeneral (TourSwitchWord.encode TourSwitchDet.Control.board) 5 false
  checkGeneral [true,false] 1 false
  let paths := routes 4
  let mut regular := 0
  let mut accepted := 0
  for mask in [:81] do
    let forbid (i : Fin 4) := ((List.finRange 4).filter (·≠i))[(mask/3^i.val)%3]?.getD i
    let board (i j : Fin 4) := decide (j≠i && j≠forbid i)
    let file := TourSwitchWord.encode board
    let within := (List.finRange 4).all (fun j=>((List.finRange 4).filter (fun i=>board i j)).length==2)
    let yes := within && brute paths file.toArray
    checkGeneral file 4 yes
    if within then regular := regular+1
    if yes then accepted := accepted+1
  IO.println s!"All 81 four-vertex row choices checked, {regular} regular and {accepted} accepted. The triangle and five-vertex no case agree."

private def pruned : IO Unit := do
  let template := (TourSwitchPaired.word 0).toArray
  let live := (List.range template.size).filter fun k=>template[k]?.getD false
  let paths := routes 6
  let mut positive := 0
  for mask in [:2^live.length] do
    let mut file := Array.replicate template.size false
    for (k,i) in live.zipIdx do
      if mask.testBit i then file := file.set! k true
    let expected := brute paths file
    match TourSwitchPairedPruned.read file.toList with
    | .outside => throw (IO.userError "deleting template edges left the domain")
    | .noTour => ensure (!expected) "a surviving permutation was rejected"
    | .tour flags next =>
      ensure (expected && flags.length==1 && along file 6 next.toArray && cyclic next.toArray) "invalid pruned tour"
      positive := positive+1
  ensure (TourSwitchPairedPruned.read (true::template.toList.tail)==.outside &&
    TourSwitchPairedPruned.read [false,true]==.outside) "an outside file passed the deletion guard"
  IO.println s!"All {2^live.length} single-block edge deletions checked against 120 cyclic orders, {positive} positive."

private def large : IO Unit := do
  let m := 31
  let n := TourSwitchPaired.Size m
  let full := TourSwitchPaired.word m
  for conflict in [false,true] do
    let marks : TourSwitchPaired.Pattern m := (fun i=>i.val%2==0,fun i=>i.val%2==1 || (conflict && i.val==0))
    let next := TourSwitchPaired.successor (TourSwitchPaired.number m).symm marks
    let file := TourSwitchWord.encode (fun i j=>decide (j=next i))
    let result := TourSwitchPairedPruned.report file
    ensure (result.work≤800*(file.length+1) && result.rawReads≤5*file.length) "indexed charge exceeded"
    match result.value with
    | .tour flags out =>
      ensure (!conflict && flags.length==32 && along file.toArray n out.toArray && cyclic out.toArray) "incorrect large tour"
    | .noTour => ensure conflict "unique large tour was lost"
    | .outside => throw (IO.userError "large subgraph was not recognized")
  let .tour _ next := TourSwitchPairedPruned.read full | throw (IO.userError "full graph did not have a tour")
  ensure (along full.toArray n next.toArray && cyclic next.toArray) "full 192-vertex tour invalid"
  IO.println s!"{full.length} raw bits, {4^(m+1)} template covers, {3^(m+1)} tours. Two single-cover subgraphs gave opposite decisions."

private def widths : IO Unit := do
  for m in [0,1,3,7,15,31] do
    let file := TourSwitchPaired.word m
    let v := TourSwitchPaired.Geometry.lastIndex m+1
    let ordinary := TourSwitchFrontier.widthAt none v file
    let hint := TourSwitchPaired.Geometry.hint m file
    let paired := TourSwitchFrontier.widthAt hint v file
    ensure (hint.isSome && ordinary==v-1 && paired≤6) "actual parsed group widths changed"
    IO.println s!"{m+1} blocks, default width {ordinary}, paired width {paired}."

end WeightedTourChecks

def main : IO Unit := do
  WeightedTourChecks.covers
  WeightedTourChecks.basis
  WeightedTourChecks.general
  WeightedTourChecks.pruned
  WeightedTourChecks.large
  WeightedTourChecks.widths
