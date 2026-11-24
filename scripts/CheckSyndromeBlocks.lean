import PhysicalPnp.ClauseSyndromeTile
import PhysicalPnp.ClauseSyndromeWork
import PhysicalPnp.ClauseSyndromeGrouping
import PhysicalPnp.ClauseSyndromeRailsRaw
import PhysicalPnp.ClauseMatchedPairsSyndromeGrouping

/-! Compare the physical board readers to direct ternary enumeration and the
original verifier. Check the automatic group choices on a redundant tile and
a globally decodable cycle. -/
namespace SyndromeChecks

open PhysicalPnp ClauseSyndrome Std.Sat

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def signals (r : ℕ) : List (Signal r) := (List.finRange r).sublists.map List.toFinset

private def auditBoards : IO ℕ := do
  let trials := signals 2
  let tiles : List (Cell 2) := trials.flatMap (fun a=>trials.map (fun b=>⟨a,b⟩))
  let boards : List (List (Cell 2)) := [[]] ++ tiles.map ([·]) ++ tiles.flatMap (fun a=>tiles.map (fun b=>[a,b]))
  let mut total := 0
  for cs in boards do
    let expected := outputs cs
    let modes := [cs.map ([·]),[cs]]
    for gs in modes do
      let reader := build gs
      for t in trials do
        for ans in [reader.run t,Rails.tryBoth gs t] do
          check (ans.isSome == decide (t∈expected)) "wrong reachability verdict"
          if let some ks := ans then
            check (reading cs ks == some t) "invalid original-order sensor settings"
          total := total+1
  return total

private def auditTile : IO Unit := do
  let cs:=Tile.cells
  let v : Vector (Cell 4) cs.length := ⟨cs.toArray,by simp⟩
  let small := Grouping.discover v 2
  let large := Grouping.discover v 3
  check (small.rest.length==3 && small.accepted.isEmpty) "two cells unexpectedly cover their span"
  check (large.rest.isEmpty && large.accepted.map List.length==[3]) "three-cell saturation was missed"
  let mut left := 0
  let mut either := 0
  for t in signals 4 do
    let a := (Rails.write (Rails.fixed cs false) t).isSome
    let b := (Rails.write (Rails.fixed cs true) t).isSome
    if a then left:=left+1
    if a || b then either:=either+1
    let report := fast [cs] t
    let some ks := report.value | throw (IO.userError "tile did not supply a possible target")
    check (report.calls≤27 && reading cs ks==some t) "tile back substitution or charge failed"
  check (left==4 && either==7 && (prepareWork [cs]).calls≤1728) "incorrect fixed-rail or block coverage"
  let cs := Cycle.board 5
  let v : Vector (Cell 6) cs.length := ⟨cs.toArray,by simp⟩
  let plan := Grouping.discover v 3
  check (plan.rest.length==6 && plan.accepted.isEmpty) "a proper cycle block passed"
  for t in signals 6 do
    let some ks := Rails.write (Rails.fixed cs false) t | throw (IO.userError "global Gaussian cycle pass failed")
    check (reading cs ks==some t) "global cycle witness failed"

private def rawCheck : IO Unit := do
  let examples : List Word := [[],HistoryCNF.serialize ([] : CNF (Fin 0)),
    HistoryCNF.serialize ([[]] : CNF (Fin 0)),
    HistoryCNF.serialize ([[(0,true),(0,true)]] : CNF (Fin 1)),
    HistoryCNF.serialize ([[(0,true)],[(0,false)]] : CNF (Fin 1)),
    HistoryCNF.serialize ([[(0,true),(0,false)]] : CNF (Fin 1))]
  for w in examples do
    for answer in [Rails.raw w,ClauseMatchedPairs.Syndrome.read w,ClauseMatchedPairs.Syndrome.readGrouped 2 w] do
      check (answer.isSome == HistoryCNF.binarySATLanguage w) "raw file wrongly accepted or rejected"
      if let some mask := answer then
        check (BinarySATVerifier.accepts w mask) "raw occurrence mask rejected"

def main : IO Unit := do
  let cases ← auditBoards
  auditTile
  rawCheck
  IO.println s!"Checked {cases} two-coordinate verdicts and their witnesses. The three-pair tile reaches all 16 signals, and the six-cell ring reaches all 64 through its first Gaussian pass."

end SyndromeChecks

def main := SyndromeChecks.main
