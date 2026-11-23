import PhysicalPnp.ClauseParityBudget
import PhysicalPnp.ClauseParityTrellis
import PhysicalPnp.ClauseWalshCliqueMatched

/-! Compare the three public searches to exhaustive assignment evaluation on every
truth set of three named variables, plus formulas with repeated clauses and
integer minima greater than one. Exercise deeper Gaussian elimination on a
matched five-variable yes/no pair. Run with lake env lean --run. -/

open PhysicalPnp
open LocalReferenceSpin (Formula)

private def deny (row : ℕ) : Std.Sat.CNF.Clause (Fin 3) :=
  List.ofFn fun i=>(i,!row.testBit i.val)

private def truthFormula (mask : ℕ) : Formula 3 :=
  ((List.range 8).filter mask.testBit).map deny

private def edgeClauses : Formula 3 :=
  [[],[],[(1,true),(1,true),(2,false)],[(0,true),(0,false)],[(2,false)],[(2,true)]]

private def check (F : Formula 3) : IO (ℕ×ℕ×ℕ) := do
  let energies := (List.range 8).map (fun j=>EqualityChainCut.violations F (fun i=>j.testBit i.val))
  let best := energies.foldl min F.length
  let x := ClauseParitySearch.minimizerVector F
  let y := ClauseParityBudget.witness F
  let pruned := ClauseParityTrellis.minimizerVector F
  let packed := HistoryCNF.serialize F
  unless EqualityChainCut.violations F x.get==best && EqualityChainCut.violations F pruned.get==best &&
      (y.isSome == (best==0)) &&
      y.all F.eval && (ClauseParityVerifier.raw packed == (best==0)) do
    throw (IO.userError s!"Parity decision disagrees with exhaustive search on {repr F}")
  let rs := ClauseParityEnergy.supports (ClauseParityEnergy.moving (ClauseWalsh.table F))
  return (best,(ParityBasis.compile rs).checks,ClauseParityBudget.budget F)

private def checkMatched (flag : Bool) : IO Unit := do
  let F := ClauseWalshClique.matched (0 : Fin 5) flag
  let terms := ClauseParityEnergy.moving (ClauseWalsh.table F)
  let rows := ClauseParityEnergy.supports terms
  let plan := ParityBasis.compile rows
  let report := plan.withInputs (ClauseParityEnergy.desired terms) fun cols target=>
    ParityTrellisSearch.report cols (ClauseParityEnergy.weights terms) target rows.length
  let answer := ClauseParityTrellis.decideFormula F
  unless answer==flag && plan.checks==10 && report.attempts≥32 do
    throw (IO.userError s!"Incorrect result on the five-variable clique with flag {flag}")
  IO.println s!"Five-variable clique, flag {flag}, {plan.checks} checks, {report.entries} retained entries, {report.attempts} attempted extensions, decision {answer}."

def main : IO Unit := do
  let all := (List.range 256).map truthFormula
  let extra := (List.range (edgeClauses.length+1)).map edgeClauses.take
  let mut yes := 0
  let mut maxChecks := 0
  let mut maxBudget := 0
  let mut maxMinimum := 0
  for F in all++extra do
    let (best,checks,budget) ← check F
    if best==0 then yes := yes+1
    maxChecks := max maxChecks checks
    maxBudget := max maxBudget budget
    maxMinimum := max maxMinimum best
  unless yes==256 && maxMinimum==3 do throw (IO.userError "Unexpected census totals")
  IO.println s!"{all.length} three-variable truth sets and {extra.length} edge cases. {yes} satisfiable. Maximum checks {maxChecks}, budget {maxBudget}, optimum violations {maxMinimum}."
  checkMatched false
  checkMatched true
