import PhysicalPnp.VerifierMaskMatched
import PhysicalPnp.PlantedWitnessRare
import PhysicalPnp.ProjectionPaddingNative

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

def main : IO Unit := do
  exhaustive
  matched
  planted
