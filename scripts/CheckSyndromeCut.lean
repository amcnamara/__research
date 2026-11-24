import PhysicalPnp.ClauseSyndromeCutRaw
import PhysicalPnp.ClauseSyndromeCutOrder

namespace SyndromeCutChecks

open PhysicalPnp PhysicalPnp.ClauseSyndrome

private def require (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)

private def edges : List (Signal 3) := [{0,1},{1,2},{0,2}]

def main : IO Unit := do
  let cells := edges.flatMap fun left=>edges.map fun right=>(⟨left,right⟩ : Cell 3)
  let targets := (List.finRange 3).sublists.map List.toFinset
  let mut tests := 0
  let mut hits := 0
  for c in cells do
    for d in cells do
      let cs := [c,d]
      let ref := outputs cs
      for t in targets do
        let got := Cut.solve cs t
        require (got.isSome == decide (t∈ref)) "Different existence verdict"
        if let some ks := got then
          require (reading cs ks == some t) "Returned choices read a different syndrome"
          hits := hits+1
        tests := tests+1
  let batch := Cut.Order.batch 3
  let paired := Cut.Order.pairs batch
  let rows := (Cut.atCut batch batch ∅).rows.length
  let curve := (List.range (paired.length+1)).map fun i=>(Cut.atCut (paired.take i) (paired.drop i) ∅).rows.length
  require (rows==27 && curve==[1,3,1,3,1,3,1]) "Two physical orders gave unexpected state counts"
  let f : LocalReferenceSpin.Formula 1 := [[(0,true)]]
  let good := HistoryCNF.serialize f
  let bad := HistoryCNF.serialize (f++[[(0,false)]])
  let out := Cut.raw good
  require (out.any (BinarySATVerifier.accepts good)) "SAT mask failed on its original word"
  require ((Cut.raw bad).isNone && (Cut.raw []).isNone) "Contradiction or malformed input accepted"
  IO.println s!"Two-cell edge boards: {tests} targets, {hits} with verified witnesses."
  IO.println s!"Six-cell edge board: {rows} midway in rounds; {curve} states with adjacent duplicates."

end SyndromeCutChecks

def main := SyndromeCutChecks.main
