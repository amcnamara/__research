import PhysicalPnp.ClauseCoverSearchBudget
import PhysicalPnp.ClauseLinearWord

open PhysicalPnp

private def expect (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s)

private def one (w : Word) (k : ℕ) (yes : Bool) : IO Unit := do
  let q := ClauseCoverSearch.rawReport k w
  expect (q.value.isSome==yes) "Unexpected result from the signed cover search"
  if let some r := q.value then
    let some F := HistoryCNF.parse w | throw (IO.userError "Returned a witness for a malformed file")
    expect (F.eval r.raw) "The returned numeric assignment violates an original clause"
  IO.println s!"{w.length} bits, depth {k}, SAT {yes}, {q.work} indexed operations."

def main : IO Unit := do
  one [false] 0 true
  one [true] 0 false
  for yes in [false,true] do
    one (ClauseLinearWord.cubeFile yes) 3 yes
