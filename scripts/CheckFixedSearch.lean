import PhysicalPnp.FixedSearchWork
import PhysicalPnp.FixedSearchPadded
import PhysicalPnp.FixedSearchLast
import PhysicalPnp.FixedSearchMaskReadout
import PhysicalPnp.FixedSearchRawClock
import PhysicalPnp.FixedProcessorThreshold
import PhysicalPnp.FixedMirrorClock
import PhysicalPnp.SpectralRawSearch
import PhysicalPnp.FixedSearchPositiveMirror
import PhysicalPnp.FixedSearchTimedGuest
import PhysicalPnp.FixedSearchPortLog
import PhysicalPnp.FixedSearchCrossingPrepared
import PhysicalPnp.FixedSearchCalibrationDistance
import PhysicalPnp.FixedSearchSharedTests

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

private def lineChecks : IO Unit := do
  let mut cases := 0
  for n in List.range 4 do
    let sender := Crossing.Preparation.send (fun (i : Fin n) (a : Crossing.Files.Payload n)=>a i)
    for u in List.range (2^n) do
      for v in List.range (2^n) do
        let a (i : Fin n) := u.testBit i.val
        let b (i : Fin n) := v.testBit i.val
        let raw := Crossing.Files.file a b
        let verdict := SpectralRawSearch.fullSolve raw
        let load (own message : Crossing.Files.Payload n) := [List.ofFn own != List.ofFn message]
        let reader := Crossing.CacheTape.reader
        let ready := Crossing.Preparation.prepared reader sender load a b
        check ((reader.run ready (raw.length+1)).control==.live 1 &&
          (reader.run ready (raw.length+2)).control==.halt verdict)
          "The distributed preparation or the first native output time was incorrect"
        let scheduled := Crossing.Parallel.run raw
        let t := 3*Crossing.Parallel.width n+3
        let direct := FixedMirror.finiteOutput FixedMirror.device raw t
        let linear := FixedMirror.finiteOutput (FixedMirror.twice FixedMirror.device) raw (3*raw.length+3)
        check (direct==(verdict,t^2) && scheduled==(verdict,raw.length^2) &&
          linear==(verdict,(3*raw.length+3)^2) && verdict==(u != v))
          "A local comparison reader disagreed with the raw SAT file or its work count"
        cases := cases+1
  IO.println s!"All {cases} canonical files agreed across raw SAT, three local readers, and a tape reading a distributed preparation."

private def feedbackChecks : IO Unit := do
  let dialog : Crossing.Preparation.Dialog (Crossing.Files.Payload 2) 2 :=
    .right (fun b=>b 0) (fun select=>.left (fun a=>a (if select then 1 else 0)) (fun _=>.done))
  for u in List.range 4 do
    for v in List.range 4 do
      let spoken := Crossing.Preparation.transcript dialog (fun i=>u.testBit i.val) (fun i=>v.testBit i.val)
      let select := v.testBit 0
      check (List.ofFn spoken==[select,u.testBit (if select then 1 else 0)])
        "The second sender did not follow the receiver's first bit"
  IO.println "All 16 two-bit name pairs followed the adaptive two-message preparation."

private def positiveChecks : IO Unit := do
  let mut cases := 0
  for n in List.range 3 do
    for u in List.range (2^n) do
      for v in List.range (2^n) do
        let raw := Positive.file (fun i : Fin n => u.testBit i.val) (fun i => v.testBit i.val)
        let verdict := HistoryCNF.binarySATLanguage raw
        check (Positive.checkCandidate raw==verdict && Positive.simulate raw==(verdict,(3*raw.length+3)^2) &&
          verdict==(u==v)) "Positive-file mirror or assignment check disagreed with the original clauses"
        cases := cases+1
  IO.println s!"All {cases} signed assignment pairs through two variables agreed across raw SAT, the witness check and the autonomous line."

private def deadlineChecks : IO Unit := do
  let mut cases := 0
  for i in [0,1,2,3,17,index firstBit] do
    for u in List.range 5 do
      let timed := TimedGuest.machine i u
      for raw in [[],[false],[true],[false,true]] do
        let got := (timed.run (timed.initial raw []) (u+1)).control
        check (got==.halt (Program.answer (catalog i) u raw)) "A timed native guest mishandled its deadline"
        cases := cases+1
  IO.println s!"All {cases} timed ordinary-machine runs reproduced the guest's exact response at the requested horizon."

private def portChecks : IO Unit := do
  let observed : PhysicalRace.Board := fun t i =>
    {⟨(10*t+(i+3).toNat)%956,Nat.mod_lt _ (by decide)⟩}
  let cells := PhysicalRace.cone observed 3
  check (cells.length==16 && (PhysicalRace.contents cells).length==15296 &&
    cells[0]?==some (observed 0 (-3)) && cells[7]?==some (observed 1 (-2)) &&
    cells.getLast?==some (observed 3 0)) "Physical record length or row ordering was incorrect"
  let board := PhysicalRace.clean 0 0
  for t in List.range 4 do
    check (PhysicalRace.log board t (BinarySATRaw.code [])==(some [],[]) &&
      PhysicalRace.log board t (BinarySATRaw.code [[]])==(none,[]))
      "A zero-variable formula had an unexpected decision or physical query"
  IO.println "The three-tick cone contained 15,296 port bits. Two valid zero-variable formulas gave empty guest records and opposite answers."

private def descriptionChecks : IO Unit := do
  let base : CNF (Fin 3) := [[(0,true)],[(1,false)],[(2,true)],[(0,true),(2,false)]]
  let target (i : Fin 3) := i.val != 1
  let qs := Disagreement.questions target base (List.finRange 3)
  check (qs.length==3) "The three-variable witness did not issue three questions"
  for (z,i) in qs.zipIdx do
    check (WitnessView.view z.1==some (i,base.relabel Fin.val) && z.2==(i==1))
      "The query lost its base formula or decoded an earlier pin as an original unit"
  let anything : CNF (Fin 1) := [[(0,true),(0,false)]]
  let yes := HistoryCNF.serialize anything
  let zeros := Disagreement.questions (fun _=>false) anything (List.finRange 1)
  check (zeros.any (fun z=>Program.answer (catalog 0) 0 z.1 != z.2) && search 0 yes==some [true])
    "One missed witness incorrectly excluded a second satisfying assignment"
  let mut cases := 0
  for i in List.range 4 do
    for u in List.range 5 do
      for x in [yes,HistoryCNF.serialize base,BinarySATRaw.code [[]],BinarySATRaw.code []] do
        let want := if i≤u then trial (Program.answer (catalog i) u) x else none
        check (ClockedDescription.decode (ClockedDescription.code i u) x==want)
          "The binary description changed the guest, timeout or witness"
        cases := cases+1
  IO.println s!"All {cases} binary descriptions obeyed their guest and timeout. All three pins recovered the original formula."
  let positiveUnit := ClockedDescription.Units.file true
  let negativeUnit := ClockedDescription.Units.file false
  check (positiveUnit.length==6 && negativeUnit.length==6 && ClockedDescription.decode [] positiveUnit==some [true] &&
    ClockedDescription.decode [false,false] negativeUnit==some [false]) "The individual unit descriptions failed"
  for j in List.range 63 do
    let c := OracleCantorCode.unrank j
    check (!(ClockedDescription.decode c positiveUnit).isSome || !(ClockedDescription.decode c negativeUnit).isSome)
      "A common five-bit description unexpectedly solved both signed units"
  IO.println "Two six-bit yes files used separate zero- and two-bit codes. All 63 shared codes through five bits missed one."
  for m in List.range 4 do
    check (!ClockedDescription.FailureRadius.test m 5 && ClockedDescription.FailureRadius.test m 6)
      "Exhausting short files and descriptions gave the wrong first failing cutoff"
  IO.println "All raw files through six bits located the first failing cutoff at six for each of four description budgets."
  check (ClockedDescription.Calibration.names positiveUnit==1 && ClockedDescription.Calibration.names negativeUnit==1 &&
    ClockedDescription.Calibration.names (HistoryCNF.serialize base)==3 &&
    ClockedDescription.Calibration.dataBits 0 0==658446234196 &&
    ClockedDescription.Calibration.dataBits 1 1==10024396086540 &&
    2^193≤ClockedDescription.Calibration.dataBits 32768 32768)
    "A variable count or installed port count disagreed with the calibration"
  IO.println "The data segment sizes of the two individual settings were 658,446,234,196 and 10,024,396,086,540 ports."
  let left := ClockedDescription.Units.question false
  let right := ClockedDescription.Units.question true
  let differences := ((left.zip right).zipIdx.filter (fun entry=>entry.1.1!=entry.1.2)).map Prod.snd
  check (left.length==11 && right.length==11 && differences==[7])
    "The two pinned unit questions differed outside their seventh-indexed bit"
  let suite := [negativeUnit,positiveUnit]
  check (ClockedDescription.SharedTests.verify 3 6 suite &&
    !ClockedDescription.SharedTests.verify 3 5 suite &&
    !ClockedDescription.SharedTests.verify 3 6 [negativeUnit] &&
    !ClockedDescription.SharedTests.verify 3 6 (BinarySATRaw.code [[]]::suite))
    "A counterexample list passed with insufficient coverage, a short cutoff or an unsatisfiable example"
  IO.println "The two-file list verified directly. Removing a file, lowering the cutoff or including a no file failed."

def main : IO Unit := do
  tapeChecks
  raceChecks
  choicesCheck
  nameChecks
  hardwareChecks
  lineChecks
  feedbackChecks
  positiveChecks
  deadlineChecks
  portChecks
  descriptionChecks
