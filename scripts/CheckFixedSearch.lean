import PhysicalPnp.FixedSearchWork
import PhysicalPnp.FixedSearchPadded
import PhysicalPnp.FixedSearchLast
import PhysicalPnp.FixedSearchMaskReadout
import PhysicalPnp.FixedSearchRawClock
import PhysicalPnp.FixedProcessorThreshold

open PhysicalPnp FixedSearch Std.Sat

private def check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

private def firstBit : Machine :=
  ⟨0,0,fun _ x => ⟨.stay,.halt (decide (x=Sum.inl (.bit true))),x⟩⟩

private def tapeChecks : IO Unit := do
  let source := Program.source firstBit
  let code := Program.spelling source
  let tab := Program.decode code
  check (tab==source && Program.volume tab==5) "The one-state program did not round-trip"
  for w in [[],[false],[true],[false,true],[true,false]] do
    for t in List.range 5 do
      let raw := firstBit.run (firstBit.initial w []) t
      let meter := Program.measuredRun tab w t
      check (meter.1.pc==Program.label raw.control && meter.1.pos==raw.pos)
        "Binary program and native tape disagree"
      check (meter.2≤t*(t+Program.volume tab+2)) "Interpreter exceeded its inspection bound"
  IO.println s!"A {code.length}-bit program description agreed with the native head on 25 runs."

private def raceChecks : IO Unit := do
  let emptyFormula := BinarySATRaw.code []
  let emptyClause := BinarySATRaw.code [[]]
  let sameName := BinarySATRaw.code [[([],true)],[([false],false)]]
  let yes := BinarySATRaw.code [[([],true),(Nat.bits 1,false)]]
  let mixed := Padded.file 1 (0 : Fin 2) (fun i=>i.val=0)
  check (search 0 emptyFormula==some []) "The unique empty assignment was missed"
  for x in [[],[true],emptyClause,sameName] do
    check (search 12 x==none && !HistoryCNF.binarySATLanguage x)
      "A malformed or inconsistent word yielded a witness"
  check ((search 0 yes).isSome && HistoryCNF.binarySATLanguage yes) "An all-positive guess was missed"
  check ((trial HistoryCNF.binarySATLanguage mixed)==some [true,false]) "Pinned exact queries missed the mixed assignment"
  check (search 8 mixed==none && HistoryCNF.binarySATLanguage mixed) "Cheap candidates unexpectedly certified the mixed file"
  for t in List.range 10 do
    for x in [emptyFormula,emptyClause,sameName,yes,mixed] do
      let measured := Work.measured t x
      check (measured.1==search t x && measured.2≤Work.limit x.length t)
        "Measured search changed an answer or exceeded its bound"
  IO.println s!"The satisfiable {mixed.length}-bit mixed file still had no witness at stage 8. Its measured charge was {(Work.measured 8 mixed).2}."

private def choicesCheck : IO Unit := do
  for n in List.range 5 do
    for mask in List.range (2^n) do
      let v (i : Fin n) := mask.testBit i.val
      let word := HistoryCNF.serialize (Padded.units v)
      let got := trial HistoryCNF.binarySATLanguage word
      check (got==some (List.ofFn v)) "A final unit failed to fix the advertised variable"
      if n ≤ 2 then
        let candidate := FixedSearchNative.mask word
        check (candidate.length==word.length && BinarySATVerifier.accepts word candidate)
          "False-first prefix recovery produced an invalid selection mask"
  IO.println "All 31 signed unit patterns through four variables produced checked assignments."

private def nameChecks : IO Unit := do
  let a : Crossing.Files.Payload 2 := fun i=>i.val=0
  let b : Crossing.Files.Payload 2 := fun i=>i.val=1
  let same := Crossing.Files.file a a
  let different := Crossing.Files.file a b
  check (same.length==27 && different.length==27 && !HistoryCNF.binarySATLanguage same &&
    HistoryCNF.binarySATLanguage different) "Canonical files did not distinguish the two names"
  for t in List.range 9 do
    check (Work.measured t same==Work.measured t NameCost.equal &&
      Work.measured t different==Work.measured t NameCost.separate)
      "Metered guest work changed under consistent numeric renaming"
  for x in [[],[false],[true],BinarySATRaw.code [[([],true)]]] do
    check (FixedSearchNative.firstZero (FixedSearchNative.mask x)==HistoryCNF.binarySATLanguage x)
      "The first canonical mask bit disagrees with raw SAT"
  IO.println "The 27-bit comparison files produced the same guest traces as their shortest representatives."

private def hardwareChecks : IO Unit := do
  let commands : List FixedProgram.Cmd := [⟨.right,.load⟩,⟨.stay,.store⟩]
  let rom := FixedProgram.tapeImage (FixedProgram.program commands) 0
  for b in [false,true] do
    let start : FixedProgram.Config := ⟨0,false,fun j => decide (j=0) && b⟩
    let data := evolve FixedProgram.rule (FixedProgram.line true rom start) 4
    check ((data 1).2.1==b) "The four-tick local copy failed"
  let off := FixedProcessorExact.portCode (FixedProgram.idle,false,none)
  let on := FixedProcessorExact.portCode (FixedProgram.idle,true,none)
  check (off.card==478 && on.card==478 && HistoryBoundaryCodeNoise.directed off on==240 &&
    HistoryBoundaryCodeNoise.directed on off==240) "Unexpected directed distance at width 956"
  IO.println "A four-tick copy preserved both control bits. Two codewords lit 478 ports each, differing in 240 ports each way."

def main : IO Unit := do
  tapeChecks
  raceChecks
  choicesCheck
  nameChecks
  hardwareChecks
