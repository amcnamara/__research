import PhysicalPnp.FoldedPulseSturmSkip
import PhysicalPnp.FoldedSATProbeFiles
import PhysicalPnp.ClauseSpectralCompleteness

/-! Run with `lake env lean --run scripts/CheckFoldedSturm.lean`.
All tabulated Hamiltonians are built from the parsed raw bytes at sample centers.
The reference model count is computed separately by Boolean enumeration. -/

open PhysicalPnp
open FoldedSAT
open FoldedSAT.Pulse.Sturm

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def typed (n : ℕ) (tag : String) (words : List Word) (multiplicity : ℕ) : IO Unit := do
  let c:=4^n
  let sizes:=[max 1 (c/2),c,2*c,4*c,8*c,16*c]
  let mut columns := #[]
  for J in sizes do
    let mut counts := #[]
    for word in words do
      let board:=RobustWitness.load word
      let reference:=ClauseSpectralCompleteness.modelCount board.source
      check (board.names==n && reference==multiplicity) "Packed dimension or truth table disagreed"
      let stat:=raw word J
      if J==c then
        check (stat.changes==rawSkip word) s!"Geometric scan disagreed on {tag}/{n}"
      if J≤32 then
        let second:=blockCount (bond J) ((List.range J).map (diagonal board.source J)) 0
        check (stat.changes==second) s!"Rational factorization disagreed on {tag}/{n}/{J}"
      counts:=counts.push stat.changes
    let some low:=counts.min? | throw (IO.userError "No controls supplied")
    let some high:=counts.max? | throw (IO.userError "No controls supplied")
    check (low==high) s!"Hidden signs changed the observed count on {tag}/{n}/{J}"
    let expected:=if J==2*c || J<c then 0 else multiplicity
    check (low==expected) s!"Grid calibration changed on {tag}/{n}/{J}"
    columns:=columns.push low
  IO.println s!"n={n} {tag} ({words.length} files, models={multiplicity}) J={sizes}: {columns}"

private def controls (n : ℕ) : IO Unit := do
  let all:=HistoryCNF.serialize (RobustWitness.guards n)
  typed n "all" [all] (2^n)
  match n with
  | 0 => typed 0 "empty-clause" [HistoryCNF.serialize ([[]] : RobustWitness.Formula 0)] 0
  | k+1 =>
    let signs:=List.ofFn (fun i : Fin (2^(k+1))=>fun j : Fin (k+1)=>i.val.testBit j.val)
    typed (k+1) "hidden" (signs.map (fun s=>ProbeFiles.word s true)) 1
    typed (k+1) "opposed" (signs.map (fun s=>ProbeFiles.word s false)) 0

def main : IO Unit := do
  let synthetic : List (List ℤ × ℕ) :=
    [([0],0),([0,0],1),([0,3,2],1),([1,1],0),([-1,-1],1),([-1,0,1],1),([-2,1,0,1],2)]
  for (rows, expected) in synthetic do
    check ((run 1 rows).changes==expected && blockCount 1 rows 0==expected)
      "Synthetic strict-inertia control disagreed"
  check ((raw [true] 1).changes==0 && rawSkip [true]==0) "Malformed input accepted"
  IO.println "Cell-centered free-end grid, integer strict Sturm count at -1/2."
  for n in List.range 4 do controls n
