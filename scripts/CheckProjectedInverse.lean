import PhysicalPnp.VerifierMaskMatched
import PhysicalPnp.PlantedWitnessRare
import PhysicalPnp.ProjectionPaddingNative
import PhysicalPnp.VerifierMaskRepairAdvice
import PhysicalPnp.VerifierMaskSingletonTest
import PhysicalPnp.VerifierMaskHybrid
import PhysicalPnp.ProjectionPaddingExperiment
import PhysicalPnp.ProjectionPaddingCompactCensus
import PhysicalPnp.ProjectionPaddingInverse

open PhysicalPnp
open VerifierMaskSlots (slots candidates)
open private table from PhysicalPnp.VerifierMaskSlotWriter

private def check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

private def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private def replay (x : Word) : IO Unit := do
  let c := table.run (table.initial x) (2*x.length+3)
  let halted := match c.ctrl with | .inr true => true | _ => false
  check (halted && c.pos==0) "The native slot writer did not halt back at the origin"
  let y:=slots .top x
  for j in List.range (x.length+2) do
    check ((c.tape j).2 == layout y [] j) "The native output tape disagreed with the public slot scan"
  check ((c.tape (-1)).2 == .blank) "The left outer cell of the output tape was occupied"

private def exhaustive : IO Unit := do
  let mut files := 0
  let mut trials := 0
  for n in List.range 8 do
    let inputs := words n
    for x in inputs do
      let masks := inputs.filter (BinarySATVerifier.accepts x)
      check (candidates x==masks) "The reduced search missed or duplicated a private configuration"
      check (VerifierMaskSingletonTest.test x == (masks.length==1)) "The singleton scan disagreed on raw or malformed input"
      check (!masks.isEmpty == HistoryCNF.binarySATLanguage x) "The accepting image disagreed with raw SAT"
      check (masks.length≤2^(n/3)) "The entropy bound failed"
      replay x
      for d in [0,1,2] do
        let padded := ProjectionPadding.record d x
        check (HistoryCNF.binarySATLanguage padded == HistoryCNF.binarySATLanguage x) "Padding changed raw SAT or repaired a malformed suffix"
        check ((slots .top padded).count true == (slots .top x).count true+2) "The padded header opened an unexpected private coordinate"
      files := files+1
      trials := trials+inputs.length
  IO.println s!"Compared all {trials} raw file/mask pairs through seven bits, replayed the native writer on {files} files, and checked {3*files} padded records."

private def raw (F : Std.Sat.CNF ℕ) : Word :=
  BinarySATRaw.code (F.map (fun c => c.map (fun l => (l.1.bits,l.2))))

private def trial (F : Std.Sat.CNF ℕ) : IO (ℕ × ℕ) := do
  let x := raw F
  let m := (candidates x).length
  let sat := (List.range 4).any (fun v => F.eval v.testBit)
  check ((m>0) == sat) "Physical multiplicity disagreed with the four semantic assignments"
  let report := VerifierMaskSingletonTest.report x
  check (report.value == (m==1) && report.work≤VerifierMaskSingletonTest.budget x.length)
    "The exact singleton report or its resource charge disagreed with enumeration"
  if let some w := VerifierMaskSingletonReader.recover x then
    check (BinarySATVerifier.accepts x w) "Unit propagation emitted an invalid private mask"
  if m==1 then
    check ((VerifierMaskSingletonReader.recover x).isSome) "A singleton file stalled during unit propagation"
  for t in List.range 3 do
    let outcome := VerifierMaskBoundedRepair.recover t x
    if let some w := outcome then
      check (BinarySATVerifier.accepts x w) "A parity repair emitted an invalid private mask"
    if m<3^(t+1) then
      check (outcome.isSome == sat) "The bounded repair missed a file under its physical threshold"
  return (1,if m==1 then 1 else 0)

private def structured : IO Unit := do
  let lits : List (ℕ×Bool) := [(0,false),(0,true),(1,false),(1,true)]
  let pairs := lits.zipIdx.flatMap (fun (l,i) => (lits.drop i).map (fun k => [l,k]))
  let rows := [[]] ++ lits.map (fun l => [l]) ++ pairs
  let mut files := 0
  let mut singletons := 0
  let mut formulas : List (Std.Sat.CNF ℕ) := [[]]
  for (c,i) in rows.zipIdx do
    formulas := [c] :: formulas
    for (d,j) in (rows.drop i).zipIdx do
      formulas := [c,d] :: formulas
      for e in rows.drop (i+j) do
        formulas := [c,d,e] :: formulas
  for F in formulas do
    let (n,s) ← trial F
    files := files+n
    singletons := singletons+s
  let unique : Std.Sat.CNF ℕ := [[(0,true),(1,true)],[(0,false),(1,true)],[(0,true),(1,false)]]
  let x := raw unique
  check ((List.range 4).countP (fun a => unique.eval a.testBit) == 1 && (candidates x).length==3)
    "The uniquely satisfiable control had the wrong model or private-state counts"
  check ((VerifierMaskSingletonReader.recover x).isNone && (VerifierMaskBoundedRepair.recover 0 x).isNone &&
    (VerifierMaskBoundedRepair.recover 1 x).isSome) "Unexpected propagation or affine behavior on the three-clause control"
  let chain : Std.Sat.CNF ℕ := ((List.range 24).reverse.map (fun i => [(i,false),(i+1,true)])) ++ [[(0,true)]]
  let y := raw chain
  let some w := VerifierMaskSingletonReader.recover y | throw (IO.userError "The reversed implication chain stalled")
  check (BinarySATVerifier.accepts y w) "The reversed chain generated an invalid mask"
  for m in List.range' 1 4 do
    let z := raw ((List.range m).map (fun i => [(i,true),(i,true)]))
    check ((candidates z).length==3^m && (VerifierMaskBoundedRepair.recover (m-1) z).isNone &&
      (VerifierMaskBoundedRepair.recover m z).isSome) "The independent doubled names violated the sharp depth threshold"
    let hint := VerifierMaskRepairAdvice.encode (List.replicate m 0)
    let some solution := VerifierMaskRepairAdvice.read z hint | throw (IO.userError "A valid first-occurrence repair hint was rejected")
    check (hint.length==2*m+1 && BinarySATVerifier.accepts z solution) "The physical hint length or decoded mask was incorrect"
    check ((VerifierMaskRepairAdvice.read z (VerifierMaskRepairAdvice.encode [2*m])).isNone &&
      (VerifierMaskRepairAdvice.read z [true]).isNone) "An out-of-range or truncated hint was accepted"
  IO.println s!"Compared both recovery algorithms on {files} clause multisets over two names, including {singletons} singleton files. Checked a 25-variable reversed chain, a unique-model nonunit control and the exact repair depth through four doubled names."

private def matched : IO Unit := do
  for j in List.range 3 do
    let low := VerifierMaskMatched.units (3*j+1)
    let high := VerifierMaskMultiplicity.file (5*j+1)
    check (low.length == high.length && (candidates low).length==1 && (candidates high).length+1==2^(5*j+1))
      "The matched unit and repeated-clause counts were incorrect"
    check (BinarySATVerifier.accepts low (slots .top low) && BinarySATVerifier.accepts high (slots .top high))
      "The fixed public scan failed either member of the matched pair"
  let j:=40
  for x in [VerifierMaskMatched.units (3*j+1),VerifierMaskMultiplicity.file (5*j+1)] do
    check (x.length==606 && BinarySATVerifier.accepts x (slots .top x)) "The linear selector failed on the long same-length control"
    replay x
  IO.println "Counted 1 and 2047 accepting masks at length 36. The same writer recovered both 606-bit controls in 1215 steps each."

private def planted : IO Unit := do
  let mut total := 0
  for d in List.range' 1 8 do
    let mut missed:=0
    for i in List.range (2^d) do
      let seed (j : Fin d) := i.testBit j.val
      let G:=PlantedWitness.Rare.sampler d
      check (PlantedWitness.check (G.file seed) (G.plant seed)) "The generator produced an invalid assignment"
      if (FixedSearch.ClockedDescription.decode (FixedSearch.ClockedDescription.code 0 0) (G.file seed)).isNone then
        missed:=missed+1
    check (missed==1) "The actual catalogue reader missed a different number of planted seeds"
    total := total+2^d
  IO.println s!"Checked {total} planted seeds at eight dimensions, with exactly one missed seed at each dimension."

private def trials : IO Unit := do
  let x := VerifierMaskMultiplicity.file 2
  let samples := VerifierMaskSlots.masks (slots .top x)
  let mut failed := 0
  let mut total := 0
  for a in samples.attach do
    for b in samples.attach do
      let draws (i : Fin 2) : VerifierMaskHybrid.pool x :=
        if i.val=0 then ⟨a.val,List.mem_toFinset.mpr a.property⟩
        else ⟨b.val,List.mem_toFinset.mpr b.property⟩
      match VerifierMaskHybrid.run 0 x draws with
      | some w => check (BinarySATVerifier.accepts x w) "Hybrid sampling returned an invalid raw mask"
      | none => failed := failed+1
      total := total+1
  check (total==16 && failed==1) "Two independent shots on the four-point slot register had the wrong failure count"
  IO.println "The first accepting slot trial returned a checked witness in 15 of 16 two-draw histories."

private def catalogue : IO Unit := do
  let mut prior := 0
  for (n,source) in [([] : Word),[],[false],[false]].zipIdx.map Prod.swap do
    let some x := ProjectionPadding.Experiment.sample 2 n | throw (IO.userError "A bounded catalogue stage lost its earlier witness")
    let d := max (n+1) prior.size
    check (x==ProjectionPadding.record d source && ProjectionPadding.strip x==source)
      "The stage altered its raw counterexample or its padding exponent"
    check (prior<x.length && ProjectionPaddingReaders.reader n.unpair.1 x != HistoryCNF.binarySATLanguage source)
      "The printed counterexample did not defeat its numbered reader"
    prior := x.length
  check ((ProjectionPadding.Experiment.sample 1 2).isNone && prior==354303)
    "The bounded diagonal census stopped at an unexpected stage or length"
  IO.println "The first four catalogue counterexamples had 12, 40, 1467 and 354303 bits. All four inverted to their original source files."
  let mut lastBits := 0
  for stage in List.range 25 do
    let some (some r) := ProjectionPadding.CompactCensus.probe (some 32) 3 stage
      | throw (IO.userError "A compact catalogue checkpoint was unexpectedly deferred or empty")
    check (ProjectionPaddingCompactRead.read stage.unpair.1 r.exponent r.source != HistoryCNF.binarySATLanguage r.source)
      "The checked compact candidate no longer disagreed with its indexed reader"
    if stage<4 then
      check (some r.file == ProjectionPadding.Experiment.sample 3 stage) "Compact replay changed the original file"
    lastBits := ProjectionPadding.CompactCensus.wireBits r.size
    if stage==24 then
      check (r.exponent==60563 && r.source==[false]) "The last compact error had a different physical spelling"
  check (lastBits==95992 && (ProjectionPadding.CompactCensus.probe (some 0) 3 0).isNone &&
    ProjectionPadding.CompactCensus.probe (some 32) 1 2 == some none)
    "A physical length, deferred cone, or exhausted source budget was misreported"
  IO.println "Replayed 25 permanent catalogue stages across five reader indices. The last physical file length needs 95992 binary digits; the run stored its source and exponent."

def main : IO Unit := do
  exhaustive
  matched
  planted
  structured
  trials
  catalogue
