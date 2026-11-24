import PhysicalPnp.TourSwitchTranslationExceptionalWork
import PhysicalPnp.TourSwitchExceptionalGraphReader

/-! Compare the exceptional-layer solver to a direct traversal for every
first permutation on five lanes and every one of the 32 switch words.
Exercise the growing equal-parity negative family with supplied tables. -/
namespace ExceptionalTourChecks
open PhysicalPnp

private def ensure (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

private def firstTables (s : ℕ) (row : Array ℕ) (flag : Bool) : TourSwitchMerge.Table (s+1) :=
  Vector.ofFn fun i => (row[(i.val+flag.toNat)%(s+1)]?.getD 0 : ℕ)

private def walks (row : Array ℕ) (first : Bool) (tail : List Bool) : Bool := Id.run do
  let n:=row.size
  let mut seen:=Array.replicate n false
  let mut current:=0
  for _ in [:n] do
    if current≥n || seen[current]?.getD true then return false
    seen:=seen.set! current true
    let mut next:=row[(current+first.toNat)%n]?.getD n
    for moved in tail do
      if moved then next:=(next+1)%n
    current:=next
  return n>0 && current==0

private def suffix (s b : ℕ) : List (TourSwitchTranslation.Layer s) :=
  List.replicate b ⟨false,0,1⟩

def five : IO Unit := do
  let mut successes:=0
  let mut evenMisses:=0
  let mut acceptedWords:=0
  for p in (List.range 5).permutations do
    let row:=p.toArray
    let passing:=(List.range 32).countP fun flags =>
      walks row (flags.testBit 0) ((List.range 4).map fun j=>flags.testBit (j+1))
    acceptedWords:=acceptedWords+passing
    let run:=TourSwitchTranslationExceptional.report (firstTables 4 row) (suffix 4 4)
    ensure (run.value.isSome==(passing>0) && run.tests≤10) "one-exception solver disagrees with the direct orbit"
    if let some (first,moves):=run.value then
      ensure (moves.length==4 && walks row first moves) "returned history did not complete the orbit"
      successes:=successes+1
    else
      let inversions:=(List.range 5).foldl (fun count i=>count+(List.range i).countP
        (fun j=>row[j]?.getD 0>row[i]?.getD 0)) 0
      if inversions%2==0 then evenMisses:=evenMisses+1
  ensure (successes==55 && evenMisses==5 && acceptedWords==768) "five-lane parity census changed"
  IO.println s!"Of 3,840 switch histories across all 120 first permutations, {acceptedWords} give a tour. {successes} first permutations admit a tour and {evenMisses} even ones fail every choice."

def scaleFour : IO Unit := do
  for k in [0,1,2,4,10] do
    let last:=6*k+6
    let lanes:=last+1
    let row:=((List.range lanes).map (fun i=>4*i%lanes)).toArray
    let run:=TourSwitchTranslationExceptional.report (firstTables last row) (suffix last last)
    ensure (run.value.isNone && run.tests==2*lanes) "an even multiplier control gained a tour or lost a residue"
    IO.println s!"The {lanes}-lane multiplication-by-four control rejected after {run.tests} reachable orbit tests."

def numbered : IO Unit := do
  let cs : Fin 1 → TourSwitchTranslation.Layer 4 := fun _=>⟨false,0,1⟩
  let e:=TourSwitchTranslation.numbering 1 4
  for yes in [false,true] do
    let base : Equiv.Perm (Fin 5) := if yes then Equiv.swap 2 3 * Equiv.swap 2 4 else Equiv.swap 2 3
    let p:=TourSwitchExceptionalGraph.rotated (s:=4) base
    let ts:=fun f=>TourSwitchMerge.initial (p f)
    let w:=TourSwitchWord.encode fun i j=>TourSwitchExceptionalGraph.edge p cs (e.symm i) (e.symm j)
    let out:=TourSwitchExceptionalGraph.run e ts cs
    ensure (w.length==100 && out.isSome==yes) "numbered one-exception control has the wrong verdict"
    if let some tour:=out then
      ensure (TourSwitchRawBranch.verify w tour) "the original whole-file verifier rejected the numbered tour"

end ExceptionalTourChecks

def main : IO Unit := do
  ExceptionalTourChecks.five
  ExceptionalTourChecks.scaleFour
  ExceptionalTourChecks.numbered
