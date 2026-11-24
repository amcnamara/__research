import PhysicalPnp.VerifierMaskHornAdaptive
import PhysicalPnp.VerifierMaskHornSharpReader
import PhysicalPnp.VerifierMaskHornHybridBalance
import PhysicalPnp.VerifierMaskHornNormalizeDominance
import PhysicalPnp.VerifierMaskHornRepeatMass
import PhysicalPnp.VerifierMaskHornRepeatEventual
import PhysicalPnp.VerifierMaskMatchedFlagsNative
import PhysicalPnp.VerifierMaskMatchedFlagsGuided
import PhysicalPnp.ProjectionPaddingReaderPrefix

open PhysicalPnp
open VerifierCoverRelax (Edges Pins Half)

private def ensure (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

private def two (a b : α) (i : Fin 2) := if i.val=0 then a else b

private def halfCandidates : List (Half 2) := do
  let a ← List.finRange 3
  let b ← List.finRange 3
  return two a b

private def pinCandidates : List (Pins 2) := do
  let a ← [none,some false,some true]
  let b ← [none,some false,some true]
  return two a b

private def weight (u : Half 2) := (u 0).val+(u 1).val

private def allowed (u : Half 2) (E : Edges 2) (p : Pins 2) :=
  E.all (fun (i,j)=>decide (2≤(u i).val+(u j).val)) &&
    (List.finRange 2).all (fun i=>(p i).all (fun b=>(u i).val == 2*b.toNat))

private def graphs : IO Unit := do
  let pairs : List (Fin 2 × Fin 2) := [(0,0),(0,1),(1,1)]
  for g in List.range 8 do
    let E := (pairs.zipIdx.filter (fun e=>g.testBit e.2)).map Prod.fst
    for p in pinCandidates do
      let all := halfCandidates.filter (fun u=>allowed u E p)
      let optimum := (all.map weight).min?
      let report := VerifierCoverRelax.report E p
      ensure (report.assignment.map (fun v=>weight v.get) == optimum) "Cut optimum disagrees with fractional enumeration"
      if let some u := report.assignment then ensure (allowed u.get E p) "Cut returned an infeasible labeling"
      ensure (decide (report.work≤VerifierCoverRelax.workBound 2 E.length)) "Cut exceeded its charge"
    for B in List.range 5 do
      let integral := (List.range 4).any (fun a=>
        E.all (fun (i,j)=>a.testBit i.val || a.testBit j.val) &&
        decide (2*((List.finRange 2).countP (fun i=>a.testBit i.val))≤B))
      let measured := VerifierCoverSearch.measured (VerifierCoverSearch.cutQuery E) B
      ensure (measured.value.isSome==integral) "Branch search disagrees with integral enumeration"
  IO.println "Checked all 72 pinned two-vertex relaxations and 40 integral budgets, including self-loops."

private def raw (F : Std.Sat.CNF ℕ) : Word :=
  BinarySATRaw.code (F.map (fun c=>c.map (fun l=>(l.1.bits,l.2))))

private def one (x : Word) (k : ℕ) (expected : Bool) : IO Unit := do
  let ans := VerifierMaskHornSelect.rawMeter k x
  ensure (ans.value.isSome==expected) s!"Unexpected raw answer at length {x.length} and depth {k}"
  ensure (decide (ans.work≤VerifierMaskHornSelect.rawScale x.length*4^k)) "Raw report exceeded its clock"
  if let some w := ans.value then
    ensure (w.length==x.length && BinarySATVerifier.accepts x w) "Returned mask failed on the original tape"

private def files : IO Unit := do
  one [] 0 false
  one [false] 0 true
  one (raw [[]]) 0 false
  one (raw [[(0,true)],[(0,false)]]) 0 false
  for m in List.range' 1 3 do
    one (raw ((List.range m).map (fun i=>[(i,true),(i,true)]))) 0 true
  let aliasFile := BinarySATRaw.code [[([],true),([false,false],true)],[([true],false),([true,false,false],false)]]
  one aliasFile 0 true
  for m in List.range' 1 3 do
    let x:=VerifierMaskHornSharp.file m
    let M := (VerifierMaskSlots.candidates x).length
    ensure (M==2^m-1) "Physical preparation count disagrees on the wide-clause control"
    if m>1 then one x (m-2) false
    one x (m-1) true
  for x in [[],[false],raw [[]],raw [[(0,true),(0,true)]]] do
    let r:=VerifierMaskHornSelect.adaptive x
    ensure (r.value.isSome==HistoryCNF.binarySATLanguage x) "Adaptive search disagrees with independent raw decision"
    if let some w := r.value then ensure (BinarySATVerifier.accepts x w) "Adaptive search returned a bad mask"
  IO.println "Checked malformed, empty, aliased and contradictory inputs, duplicated rows, adaptive search and the exact threshold at depths 0, 1 and 2."

private def controls : IO Unit := do
  for x in [[],[false],raw [[(0,true)]],raw [[(0,true)],[(0,false)]]] do
    let M:=(VerifierMaskSlots.candidates x).length
    for r in List.range 3 do
      let y:=VerifierMaskHornPadding.pad r x
      ensure (HistoryCNF.binarySATLanguage y==HistoryCNF.binarySATLanguage x && y.drop (y.length-x.length)==x)
        "The tautology prefix changed the public answer or suffix"
      let count:=(VerifierMaskSlots.candidates y).length
      ensure (decide (count≤6^r*M) && (!HistoryCNF.binarySATLanguage x || decide (3^r≤count)))
        "Physical count outside the padding bounds"
      ensure (VerifierMaskSlotSuperposition.h y==4*r+VerifierMaskSlotSuperposition.h x) "Unexpected sign-slot count"
      if r>0 then one y (r-1) false
      let clean:=VerifierMaskHornNormalize.recover 0 y
      ensure (clean.isSome==(VerifierMaskHornNormalize.recover 0 x).isSome) "Cleanup changed success under padding"
      if let some w:=clean then ensure (BinarySATVerifier.accepts y w) "Cleaned reader returned an invalid original mask"
  for x in [[],[false],[true],raw [[]]] do
    let y:=VerifierMaskHornRepeat.pad x
    ensure (y.length==15*x.length && VerifierMaskHornRepeat.strip y==x) "Native packet spelling failed to round trip"
    let count:=(VerifierMaskSlots.candidates y).length
    ensure ((count>0)==HistoryCNF.binarySATLanguage x && decide (count≤2*3^x.length*(VerifierMaskSlots.candidates x).length))
      "Same-name count or native source answer disagreed"
  for cutoff in [0,1,7] do
    for x in [[],[true],[false],raw [[]],raw [[(0,true)],[(0,false)]]] do
      let y:=VerifierMaskHornRepeat.pastCutoff cutoff x
      ensure (y.length==15*(8+2*cutoff+x.length) && HistoryCNF.binarySATLanguage y==HistoryCNF.binarySATLanguage x)
        "Moving a short input past the fixed cutoff changed its raw size or SAT verdict"
  let sameName:=BinarySATRaw.code (List.replicate 2 (VerifierMaskHornPadding.block ([]:Word)))
  let twoNames:=VerifierMaskHornPadding.pad 2 [false]
  ensure ((VerifierMaskSlots.candidates sameName).length==18 && (VerifierMaskSlots.candidates twoNames).length==36)
    "Shared-sign consistency failed on two otherwise identical four-switch rows"
  ensure (ProjectionPaddingReaders.darkPrefix 126) "One of the first 128 indices has an unexpected clock"
  IO.println "Checked 12 tautology paddings with normalization, 4 native images, 15 cutoff rewrites, shared-sign counts 18 and 36, and the two languages at the first 128 catalogue indices."

private def matchedFlags : IO Unit := do
  let machine:=VerifierMaskMatchedFlagsNative.machine
  let fast:=VerifierMaskMatchedFlagsFastHead.machine
  for n in [0,1,5,20] do
    let no:=VerifierMaskMatchedFlags.file n false
    let yes:=VerifierMaskMatchedFlags.file n true
    let changed:=(no.zip yes).zipIdx.filter (fun s=>s.1.1 != s.1.2)
    ensure (changed.map Prod.snd==[14*(11+4*n)+(7+2*n)] && no.length==15*(11+4*n) && yes.length==no.length)
      "Matched files did not differ at exactly the stated sign"
    ensure (VerifierMaskSlots.slots .top no==VerifierMaskSlots.slots .top yes) "Matched preparations have different switch layouts"
    for b in [false,true] do
      let x:=VerifierMaskMatchedFlags.raw n b
      let y:=VerifierMaskMatchedFlags.file n b
      let M:=(VerifierMaskSlots.candidates x).length
      ensure (M==b.toNat && (HistoryCNF.parse y).isSome) "A matched public file is malformed or has the wrong source fiber"
      let result:=machine.run (machine.initial y []) (y.length+1)
      ensure (result.control==.halt b) "One-pass native reader missed the changed sign"
      let address:=14*(11+4*n)+(7+2*n)
      let poised:=fast.run (fast.initial y []) address
      ensure (poised.pos == (address:ℤ) && poised.control == .live 12) "Early reader missed the sign address or halted too soon"
      ensure ((fast.step poised).control == .halt b) "Early reader gave the wrong verdict at the first possible tick"
  IO.println "Checked both valid files at 165, 225, 465 and 1,365 bits. The faster head first halts at 162, 220, 452 and 1,322 ticks."
  let wire:=VerifierMaskMatchedFlags.wire
  let origin : Bool → ℕ → List Bool × ℕ := fun b t =>
    let row:=wire.start (VerifierMaskMatchedFlags.file 0 b)
    contract wire.tick t (segment row (-(t:ℤ)) (2*t+1))
  ensure (origin false 160 == origin true 160) "The origin distinguished the pair before the sign could reach it"
  for b in [false,true] do
    ensure (origin b 161 == ([b],161^2)) "The radius-one wire missed the sign on its first possible tick"
  IO.println "Evolved the two-state wire on both 165-bit files. The origin readings agree at 160 ticks and give both verdicts at 161."

def main : IO Unit := do
  graphs
  files
  controls
  matchedFlags
