import PhysicalPnp.AnchoredWordRawCost
import PhysicalPnp.AnchoredWordControlRaw
import PhysicalPnp.AnchoredGridSearch
import PhysicalPnp.AnchoredWordGrid
import PhysicalPnp.AnchoredWordLocation
import PhysicalPnp.AnchoredWordProjectionGridPins

/-! Check the integer mesh against independent SAT evaluation, including
the measured setup and the order-independent grid certificates. -/
open PhysicalPnp AnchoredWord

private def check (h : ℕ) (w : Word) (expected : Option Bool) : IO Unit := do
  let result := Work.compileMesh h w
  unless result.work ≤ Work.bound w.length h do throw (IO.userError "construction exceeded its bound")
  unless result.value.map (fun xs => xs.contains (-2)) == expected do
    throw (IO.userError "the emitted mesh reported the wrong verdict")
  if let some ys := result.value then
    let some ⟨n,rs⟩ := AnchoredWordCNF.load h w | throw (IO.userError "mesh without a parse")
    unless ys == samples rs n && ys.length == 2*(states rs).length+1 do
      throw (IO.userError "amplitude list disagrees with symbolic mesh")
    for (y,i) in ys.zipIdx do
      unless (if i%2 == 0 then y == 2 else y == 2 || y == -2) do
        throw (IO.userError "wrong endpoint or center amplitude")

private def ordered (name : String) (o : AnchoredGrid.Order 18) : IO Unit := do
  let c := AnchoredGrid.produce o (by decide)
  unless decide (GridWitnessOrder.Adj (o c.left) (o c.right)) && c.free.card ≥ 2 do
    throw (IO.userError "invalid separated edge")
  let free := (List.finRange (18*18)).filter fun i => i ∈ c.free
  for i in free do
    unless c.left < i && i < c.right && !decide (GridWitnessOrder.Adj (o c.left) (o i)) &&
        !decide (GridWitnessOrder.Adj (o c.right) (o i)) do
      throw (IO.userError "site outside the isolated interval")
    for j in free do
      if decide (GridWitnessOrder.Adj (o i) (o j)) then throw (IO.userError "adjacent free sites")
  IO.println s!"grid {name}: span {c.right.val-c.left.val}, {free.length} free sites, at least {2^free.length} records on this edge"

private def sensor (t : AnchoredWordControl.Bits (n+3)) (b : Bool) : IO Nat := do
  let w := AnchoredWordControl.file t b
  let some ⟨dim,rs⟩ := AnchoredWordCNF.load 0 w | throw (IO.userError "missing sensor fixture")
  let labels := (flags rs dim).toList
  for (on,i) in labels.zipIdx do
    for offset in [3,5] do
      let got := Location.candidate rs dim (16*i+offset) (16*labels.length)
      unless got == (if on then some (List.ofFn t) else none) do
        throw (IO.userError "rounded location failed to select the original witness")
  unless labels.contains true == b do throw (IO.userError "incorrect set of active cells")
  return 2*labels.length

private def pins (m : ℕ) : IO Unit := do
  let positive := AnchoredWordProjection.Pins.matched m true
  let negative := AnchoredWordProjection.Pins.matched m false
  let changes := (positive.zip negative).countP fun (a,b) => a != b
  unless positive.length == negative.length && changes == 1 do
    throw (IO.userError "pinned grid pair lost its one-bit difference")
  unless AnchoredWordProjection.Pins.amplitudes 0 positive == some [2,-2,2] &&
      AnchoredWordProjection.Pins.amplitudes 0 negative == some [2,2,2] do
    throw (IO.userError "pinned grid mesh disagrees with edge compatibility")
  IO.println s!"pinned side {m+4}: {positive.length} bits per file, one change, opposite three-knot fields"

def main : IO Unit := do
  let mut passed := 0
  for n in [0:5] do
    for i in [0:2^(n+3)] do
      let t : AnchoredWordControl.Bits (n+3) := fun j => i.testBit j.val
      for b in [false,true] do
        check 0 (AnchoredWordControl.file t b) (some b)
        passed := passed+1
  check 0 [] none
  check 0 [false] (some true)
  check 0 [true,false,false] (some false)
  IO.println s!"checked {passed} signed control meshes and three syntax boundaries"
  let mut readings := 0
  for n in [0:5] do
    let t : AnchoredWordControl.Bits (n+3) := fun i => i.val % 3 == 1
    for b in [false,true] do
      readings := readings + (← sensor t b)
  IO.println s!"checked {readings} rounded sensor positions against the original hidden words"
  ordered "row" (GridWitnessOrder.number 18).symm
  ordered "column" ((GridWitnessOrder.number 18).symm.trans (Equiv.prodComm _ _))
  ordered "reversed" ((Fin.revPerm (n:=18*18)).trans (GridWitnessOrder.number 18).symm)
  for m in [0:4] do pins m
