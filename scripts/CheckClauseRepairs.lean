import PhysicalPnp.ClauseAffineFilterControl
import PhysicalPnp.ClauseAffineScopeRaw
import PhysicalPnp.ClauseOccurrenceCycleShape
import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.ClauseOverlapWeights
import PhysicalPnp.ClauseRepairRawWork
import PhysicalPnp.ClauseTriangleRepairWork
import PhysicalPnp.ClauseImplicationTrianglesBoundary
import PhysicalPnp.ClauseImplicationTernaryCoverRepair
import PhysicalPnp.ClausePairBlindWord
import PhysicalPnp.ClausePairObservation

open PhysicalPnp
open ClauseOverlapLadder (formula marker)
open LocalReferenceSpin (Formula)

private def expect (test : Bool) (description : String) : IO Unit :=
  unless test do throw (IO.userError description)

private def check (w : Word) (method : ClauseRepairRaw.Method) (expected : Bool) : IO ℕ := do
  let output := ClauseRepairRawWork.report method w
  expect (output.value.isSome==expected) s!"Unexpected repair on {w.length} bits"
  if let some found := output.value then
    let original := HistoryCNF.parse w
    expect (original.any (fun f=>f.eval found.raw)) "Returned named assignment fails its input"
  return output.work

private def scrambled (F : Formula n) : Word :=
  BinarySATRaw.code ((F.map fun c=>c.reverse.map fun (i,b)=>
    ((5000+5*(n-1-i.val)).bits++[false,false],b)).reverse)

private def ladders : IO Unit := do
  for b in [1,2,4,8,16] do
    let a := fun _ : Fin b=>false
    for sign in [false,true] do
      let F := formula a (marker b sign)
      let w := HistoryCNF.serialize F
      let linear ← check w .linear (!sign)
      let filtered ← check w .filtered (!sign)
      let reordered := scrambled F
      let _ ← check reordered .linear (!sign)
      let _ ← check reordered .filtered (!sign)
      IO.println s!"{b} shared bits, SAT {(!sign)}, {w.length} input bits, linear work {linear}, filtered work {filtered}, scrambled input {reordered.length} bits."

private def duplicate : IO Unit := do
  for (b,terms,k,entries,attempts) in [(1,10,5,34,66),(2,16,8,88,174),(4,28,14,180,358),
      (8,52,26,364,726),(16,100,50,732,1462)] do
    for sign in [false,true] do
      let a := fun _ : Fin b=>false
      let d := marker b sign
      let w := HistoryCNF.serialize (ClauseOverlapWeights.weighted a d)
      let some p := SpectralRawFormula.parse w | throw (IO.userError "Weighted file failed to parse")
      let old := ClauseOverlapLadder.measure w.length p.formula
      expect (old.answer==(!sign) && old.movingTerms==terms && old.checks==k &&
        old.entries==entries && old.attempts==attempts) "Unexpected weighted parity comparison"
      let _ ← check w .linear (!sign)
      IO.println s!"{b} duplicated clauses, SAT {(!sign)}, {k} checks, {entries} retained entries, {attempts} attempted transitions."
  for sign in [false,true] do
    let draw := ClauseOverlapWeights.dimensions (fun _ : Fin 32=>false) (marker 32 sign)
    expect (draw.any (fun d=>d.bits==13765 && d.movingTerms==196 && d.rank==98 && d.checks==98))
      "Unexpected 32-link syndrome dimensions"

private def controls : IO Unit := do
  for flag in [false,true] do
    let w := ClauseOverlapCube.word flag
    for method in [ClauseRepairRaw.Method.linear,.filtered] do
      let _ ← check w method flag
      if let some r := ClauseRepairRaw.search method w then
        expect ([r.raw 0,r.raw 1,r.raw 2]==[false,true,false]) "Unexpected cube witness"
  let tied := HistoryCNF.serialize ClauseAffineFilterControl.tied
  let _ ← check tied .linear false
  let work ← check tied .filtered true
  let _ ← check (HistoryCNF.serialize ClauseAffineFilterControl.either) .filtered false
  let small : Formula 2 := [[(0,true),(1,true),(1,true)],[(0,false),(0,false),(1,false)]]
  have slots : ClauseOccurrenceCycle.ThreeSlots small := by
    intro c hc
    simp only [small,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> rfl
  let hidden := ClauseOccurrenceCycle.encode small slots
  let w := HistoryCNF.serialize hidden
  let _ ← check w .linear false
  let _ ← check w .filtered false
  let witness := ClauseOccurrenceCycle.lift (ClauseOccurrenceCycle.source small slots) (fun i=>i==0)
  expect (hidden.eval witness) "Hidden satisfiable control lost its model"
  IO.println s!"Eight-row cube recovered 010, filtered equality/OR repair took {work} operations on {tied.length} bits, both methods missed the satisfiable {w.length}-bit occurrence control."

private def quotientCheck (w : Word) (expected : Bool) : IO ℕ := do
  let q := ClauseTriangleRepair.report w
  expect (q.value.isSome==expected) s!"Unexpected quotient result on {w.length} bits"
  if let some r := q.value then
    expect ((HistoryCNF.parse w).any (fun F=>F.eval r.raw)) "Quotient witness fails original clauses"
  return q.work

private def quotientLadders : IO Unit := do
  let triangle := HistoryCNF.serialize ClauseImplicationTriangles.triangleOr
  let square := HistoryCNF.serialize ClauseImplicationTriangles.squareOr
  let _ ← quotientCheck triangle true
  let _ ← quotientCheck square false
  let covered := ClauseImplicationTernaryCover.control
  let _ ← quotientCheck (HistoryCNF.serialize covered) false
  expect (covered.eval (fun _=>true)) "Covered implication example lost its data model"
  expect (ClauseImplicationTernaryCover.repair covered==some #v[true,true,true,false,false,false])
    "Projection failed to recover the six-site witness"
  let edges := ClauseImplicationTernaryCover.detect covered
  for i in List.finRange 3 do
    expect (edges.contains (ClauseImplicationTernaryCover.fromSite i,ClauseImplicationTernaryCover.toSite i))
      "A projected local table lost an implication"
  for b in [1,2,4] do
    for sign in [false,true] do
      let a := fun _ : Fin b=>false
      let d := marker b sign
      let F := formula a d
      have slots : ClauseOccurrenceCycle.ThreeSlots F := fun _ h=>(ClauseOverlapLadder.clause_shape a d h).1
      let hidden := ClauseOccurrenceCycle.encode F slots
      let w := HistoryCNF.serialize hidden
      let _ ← check w .linear false
      let work ← quotientCheck w (!sign)
      let _ ← quotientCheck (scrambled hidden) (!sign)
      IO.println s!"{b} shared bits with private copies, SAT {(!sign)}, {w.length} input bits, {work} charged quotient operations."

private def localReadings : IO Unit := do
  for yes in [true,false] do
    let F := ClausePairObservation.formula yes
    let w := HistoryCNF.serialize F
    let models := ((Transmission.assignments 11).filter (fun x=>F.eval x)).length
    expect (models==(if yes then 896 else 0)) "Matched 13-clause file has the wrong model count"
    for k in List.finRange 13 do
      for i in List.finRange 3 do
        for j in List.finRange 3 do
          for a in [false,true] do
            for b in [false,true] do
              let value := ClausePairObservation.response yes ⟨k,i,j,a,b⟩
              expect (value==decide (i≠j ∨ a=b)) "Unexpected within-clause pair support"
    let answer := ClausePairObservation.triple (ClausePairObservation.signAt yes 7) ClausePairObservation.setting
    expect (answer==yes && (ClausePairBlindWord.search w).isNone) "Unexpected projected repair or ternary observation"
    IO.println s!"{w.length}-bit matched file, {models} models, 468 local pair queries, ternary test {answer}."
  for original in [[false],[true]] do
    let w := ClausePairBlindWord.file original
    let some p := SpectralRawFormula.parse w | throw (IO.userError "Proper ternary output failed to parse")
    expect (p.formula.length==376 && p.formula.all (fun c=>c.length==3)) "Ternary recoding has wrong dimensions"
    expect ((ClausePairBlindWord.search w).isNone) "Pair-based search unexpectedly returned a witness"
    IO.println s!"Source {original}, SAT {HistoryCNF.binarySATLanguage original}, proper ternary output {w.length} bits, {p.formula.length} clauses."

def main : IO Unit := do
  controls
  ladders
  duplicate
  quotientLadders
  localReadings
