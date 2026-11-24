import PhysicalPnp.FixedSearchParityExperiment
import PhysicalPnp.FixedSearchDotSpacer
import PhysicalPnp.FixedSearchDotRadiusScale
import PhysicalPnp.FixedSearchDotWitnessMeter
import PhysicalPnp.FixedSearchDotSpacerReader
import PhysicalPnp.FixedSearchDotGreedyReaderQuery
import PhysicalPnp.TransmissionGather

open PhysicalPnp FixedSearch

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def bits (n k : ℕ) (i : Fin n) := k.testBit i.val

private def parityChecks : IO Unit := do
  let mut count := 0
  let mut queries := 0
  for n in List.range 7 do
    let mut wrong := 0
    let mut misses := 0
    for k in List.range (2^n) do
      let x := bits n k
      let input := ParityWitness.file x
      let needed := ParityWitness.witness x
      let first := QuantumRawParity.word x
      let tests := Disagreement.questions needed (ParityWitness.core x) (List.finRange (n+1))
      check (first == [true,true,false,false,false] ++ input &&
        tests.head? == some (first,ClauseOverlapLadder.total x)) "The first parity pin had the wrong spelling or sign"
      check (trial ParityReader.ordinary input == some (List.ofFn needed)) "The raw scanner lost a witness"
      for (q,v) in tests do
        check (ParityReader.ordinary q == v) "A later pinned query received a wrong reply"
        queries := queries+1
      let scan : Program.Table := [List.replicate 4 ⟨.right,2,0⟩]
      let seen := ParityProbe.observed scan first.length x
      check (seen.card == n) "A full tape sweep failed to inspect an original sign"
      let blind : Program.Table := []
      let u := n-1
      check ((ParityProbe.observed blind u x).card == 0) "A default halting table observed an edge sign"
      if Program.answer blind u first != ClauseOverlapLadder.total x then wrong := wrong+1
      if (trial (Program.answer blind u) input).isNone then misses := misses+1
      count := count+1
    if n>0 then
      check (2*wrong == 2^n && misses == 2^n-1) "First-query errors or complete witness failures miscounted"
  IO.println s!"The native-equivalent reader recovered {count} distinct witnesses and answered all {queries} greedy questions."
  IO.println "For each width 1 through 6, a blind table missed exactly half of first replies. Only the all-zero edge vector gave it a verified witness."

private def splitChecks : IO Unit := do
  let n := 4
  let g := 2
  let mut count := 0
  let mut wrong := 0
  let mut paddedLength := 0
  for i in List.range (2^n) do
    let a := bits n i
    for j in List.range (2^n) do
      let b := bits n j
      let target := DotWitness.witness a b
      let input := DotSpacer.file g a b
      let first := DotSpacer.query g a b
      let questions := Disagreement.questions target (DotSpacer.formula g a b) (List.finRange (DotWitness.width n))
      let unpadded := DotWitness.file a b
      let work := DotWitness.report unpadded
      check (work.1 == List.ofFn target && work.2 ≤ 4*unpadded.length+10)
        "Raw data recovery lost a witness bit or exceeded its cursor budget"
      let spacedWork := DotSpacerReader.report input
      check (DotSpacerReader.unspace input == unpadded && spacedWork.1 == List.ofFn target &&
        spacedWork.2 ≤ 9*input.length+26) "Removing the spacer changed a byte, a witness bit, or the work bound"
      check (first == DotWitness.prefixBits a ++ DotSpacer.gap n g ++ DotWitness.suffix b &&
        questions.head? == some (first,DotWitness.dot a b)) "Moving the two data blocks altered the first witness test"
      check (input.length == (DotWitness.file a b).length+8*g &&
        (DotWitness.prefixBits a).length == DotWitness.cut n) "The spacer moved with the data"
      let reply := (a 0 && b 0) ^^ (a 1 && b 1)
      let ask (q : Word) := if q == first then reply else (questions.lookup q).getD false
      let found := trial ask input
      if reply == DotWitness.dot a b then
        check (found == some (List.ofFn target)) "A correct first reply and correct continuation missed the model"
      else
        check found.isNone "A wrong first reply passed the original SAT check"
        wrong := wrong+1
      count := count+1
      paddedLength := input.length
  check (count == 256 && wrong == 96) "Two communicated bits gave the wrong four-coordinate error count"
  for gap in [0,1,7,31] do
    let empty := bits 0 0
    check (DotSpacerReader.solve (DotSpacer.file gap empty empty) == [true] &&
      DotSpacerReader.unspace (DotSpacer.file gap empty empty) == DotWitness.file empty empty)
      "The filter mistook the zero-width terminal directory for spacer clauses"
  IO.println s!"Two sent bits and an exact continuation missed {wrong} of {count} split files. Each padded positive file was {paddedLength} bits long."

private def lineChecks : IO Unit := do
  for n in List.range 9 do
    for k in List.range (2^n) do
      let x := bits n k
      let got := List.ofFn (Transmission.Gather.received x)
      let sent := (List.finRange n).map (Transmission.Gather.traffic x)
      check (got == List.ofFn x && sent.sum == n*(n+1)/2) "Nearest-neighbor gathering lost a bit or overcounted a wire"
  IO.println "The receiver recovered all 511 words through length eight with the predicted traffic at every width."

private def greedyChecks : IO Unit := do
  let mut files := 0
  let mut rounds := 0
  for n in List.range 5 do
    for g in [0,1,7,31] do
      for i in List.range (2^n) do
        for j in List.range (2^n) do
          let a := bits n i
          let b := bits n j
          let input := DotSpacer.file g a b
          let target := DotWitness.witness a b
          let questions := Disagreement.questions target (DotSpacer.formula g a b) (List.finRange (DotWitness.width n))
          for (q,v) in questions do
            check (q.length ≤ 2*input.length && DotGreedyReader.answer q == v)
              "The four-cursor native predictor missed a packed witness bit or the question exceeded twice the file length"
            rounds := rounds+1
          check (trial DotGreedyReader.answer input == some (List.ofFn target)) "The full four-cursor search lost a witness"
          files := files+1
  IO.println s!"One native predictor answered all {rounds} pin queries and returned the unique witness on all {files} spaced files."

private def cutoffChecks : IO Unit := do
  let mut count := 0
  for j in List.range 3 do
    let limit := 4*j+3
    let s := DotRadius.span j
    let n := DotRadius.dimension j
    for r in List.range (2^(limit+1)-1) do
      let c := OracleCantorCode.unrank r
      let (i,u) := (OracleCantorCode.rank c).unpair
      check (c.length ≤ limit) "A short catalogue enumeration crossed its bit budget"
      if i ≤ u then
        check (u<s^2 && u+1≤2*s*(s+1) && 8*((u+1)*(i+5)+4)^s≤2^n)
          "An eligible clock or physical crossing alphabet exceeded the radius construction"
      count := count+1
  check ((DotRadius.cutoff 64+1).size == 85 && (DotRadius.cutoff 256+1).size == 281 &&
    (DotRadius.cutoff 1024+1).size == 1053) "A reported cutoff bit length changed"
  IO.println s!"All {count} descriptions in the three small catalogues met their clock conditions or were ineligible. The larger cutoffs use 85, 281 and 1053 binary digits."

def main : IO Unit := do
  parityChecks
  splitChecks
  lineChecks
  cutoffChecks
  greedyChecks
