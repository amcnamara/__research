import PhysicalPnp.FoldedPulseInteger
import PhysicalPnp.FoldedPulseIndexReaders
import PhysicalPnp.FoldedPulseNormNoise
import PhysicalPnp.FoldedPulseMixtureProbeBatches
import PhysicalPnp.FoldedPulseWaveWitness

/-! Compare exact quadrature of the raw integer gates, direct Boolean
enumeration, and signed clause contraction. The analytic equalities and
their infinite-dimensional quantifiers are checked in the imported proofs. -/
namespace CheckFoldedPulseReadout

open PhysicalPnp FoldedSAT

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def enumerate (F : RobustWitness.Formula n) : ℕ :=
  ((List.range (2^n)).filter fun mask => F.eval (fun i => mask.testBit i.val)).length

/-- Integral of a power over an affine segment, divided by its width. -/
private def segment (p : ℕ) (a b : ℚ) : ℚ :=
  ((List.range (p+1)).map (fun k => a^k*b^(p-k))).sum / (p+1)

private def quadrature (w : Word) : IO Unit := do
  let b := RobustWitness.load w
  let count := enumerate b.source
  check (ClauseCubeMass.raw w == count) "Clause contraction disagrees with direct enumeration."
  let m := 2*4^b.names
  let mut samples : Array ℚ := #[]
  for j in [:m+1] do
    let meter := Pulse.Integer.report b.source m j
    let q : ℚ := (meter.value : ℚ)/(2*m)
    check (0 ≤ q && q ≤ 1 && meter.work ≤ 22*(w.length+1)+6) "Fixed-point pulse bounds failed."
    check (q == Pulse.value b.source ((j:ℚ)/m)) "Raw integer and rational circuit disagree."
    samples := samples.push q
  for p in [1,2,3,5] do
    let mut total : ℚ := 0
    for j in [:m] do
      total := total + segment p samples[j]! samples[j+1]!
    let expected : ℚ := (count:ℚ)/((p+1)*4^b.names)
    check (total/m == expected) "Exact quadrature disagrees with accepted assignments."
  for mask in [:2^b.names] do
    let s (i : Fin b.names) := mask.testBit i.val
    let center := 8*(Evaluator.Certificate.witness s).val
    for j in [center-7,center,center+7] do
      let measured := Pulse.measuredWord b.names j
      check (measured == Vector.ofFn s && Pulse.checkBin w j == b.source.eval s)
        "Quantized positions inside one chamber must recover its original assignment."

private def sampleFiles : List Word := Id.run do
  let mut out := [[],[true],HistoryCNF.serialize ([] : RobustWitness.Formula 0),
    HistoryCNF.serialize ([[]] : RobustWitness.Formula 0)]
  for n in [0,1,2,3] do
    out := ClauseCubeMass.file (ClauseCubeMass.Overlap.formula n)::out
    out := ClauseCubeMass.file (ClauseCubeMass.RawExamples.units n)::out
  for m in [:8] do
    let s : ProbeFiles.Signs 3 := fun i => m.testBit i.val
    out := ProbeFiles.word s true :: ProbeFiles.word s false :: out
  return out

private def checkContractions : IO Unit := do
  for n in [:9] do
    let f := ClauseCubeMass.Overlap.formula n
    let u := ClauseCubeMass.RawExamples.units n
    let r := ClauseCubeMass.Work.report f
    check (r.joins ≤ n*(n+2) && r.probes ≤ n*(n+2)*(2*n+5)) "Overlap meter exceeded its bounds."
    check ((ClauseCubeMass.table f).length ≤ n+2) "Overlapping-clause table overflowed."
    check ((ClauseCubeMass.table u).length == 2^n && ClauseCubeMass.count u == 1)
      "Independent units lost live table entries or their unique model."
    for tag in [false,true] do
      let word := ClauseDecisionMass.Family.file f tag
      let answer := (ClauseDecisionMass.Family.reader.run (ClauseDecisionMass.Family.reader.initial word []) 8).control
      check (answer == .halt tag) "Eight-transition positivity verdict failed."
      let expected := if tag then 2^n+enumerate f else 0
      check (enumerate (RobustWitness.load word).source == expected) "Guarded raw model count changed."

/- These integer witnesses test the strict decisions at the actual
calibration constants independently of real-number evaluation. -/
example : Pulse.order 20 = 47 := by
  have hi : (21:ℕ).size ≤ 5 := Nat.size_le.mpr (by decide)
  have lo : 4 < (21:ℕ).size := Nat.lt_size.mpr (by decide)
  change 40+(21:ℕ).size+2 = 47
  omega
example : (48:ℚ)/128 - 449/512 = -(257/512) := by norm_num
example : (1/2:ℚ)+1/2048 ≤ 513/1024 ∧ (513/1024:ℚ)+1/2048 < 257/512 := by norm_num
open Pulse.MixtureProbe in
example : ¬∃ T : Reader, Reliable 7 (1/8) T ∧ ∀ reply h, (observe reply T h).2 ≤ 85 :=
  (eighth_iff 7 85).not.mpr (by decide)

def run : IO Unit := do
  for w in sampleFiles do quadrature w
  checkContractions
  IO.println s!"Exact circuit quadrature at four moment orders on {sampleFiles.length} raw files. Clause and tape controls passed through eight variables."

end CheckFoldedPulseReadout

def main : IO Unit := CheckFoldedPulseReadout.run
