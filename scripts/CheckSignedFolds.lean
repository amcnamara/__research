import PhysicalPnp.ClauseLinearFoldRawWork
import PhysicalPnp.ClauseLinearWord
import PhysicalPnp.ClauseMixedCoverCost
import PhysicalPnp.ClausePureRepairWork

open PhysicalPnp

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def verified (word : Word) (result : Option SpectralRawSearch.Result) (expected : Bool) : IO Unit := do
  check (result.isSome==expected) "Signed reader gave the wrong verdict"
  if let some r := result then
    let some f := HistoryCNF.parse word | throw (IO.userError "Witness on an invalid binary word")
    check (f.eval r.raw) "Recovered assignment violates the original raw clauses"

private def controls (yes : Bool) : IO Unit := do
  let filler := ClauseCoverSearchOrder.word 6 yes
  let pureRead := ClausePureRepair.rawReport 1 filler
  verified filler pureRead.value yes
  check (pureRead.work==if yes then 334870 else 1923544) "Unexpected polarity-census cost"
  for k in List.range 3 do
    let connected := ClauseMixedCover.word k yes
    verified connected (ClauseQuotientCoverSearch.search 1 connected) yes
  let word := ClauseLinearWord.cubeFile yes
  let some p := SpectralRawFormula.parse word | throw (IO.userError "Linear control failed to parse")
  let reduced := ClauseLinearFold.preprocess p.formula
  check (word.length==1489 && p.formula.length==48 && reduced.patterns.length==8 &&
    reduced.result.length==8) "Expected eight six-clause folds"
  let report := ClauseLinearFold.rawReport 1 word
  verified word report.value yes
  IO.println s!"SAT {yes}, six fillers {pureRead.work} operations. Three connected inputs verified. On the {word.length}-bit linear file, 48 rows folded to 8 in {report.work} indexed operations."

def main : IO Unit := do
  controls false
  controls true
