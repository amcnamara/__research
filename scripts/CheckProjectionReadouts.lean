import PhysicalPnp.ClauseFrontierDefaultOrderGrowth
import PhysicalPnp.ClauseFrontierSupportExperiment

/-! Independently enumerate the reader's public suffixes and the guarded
word's dense legal states. The copy thresholds use integer arithmetic. -/
namespace ProjectionReadoutChecks

open PhysicalPnp
open ClauseFrontier
open ClauseFrontierSupportReadout.Occupancy

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def denseCounts (n : ℕ) (sign : Bool) : IO (ℕ × ℕ) := do
  let w := Pair.raw n sign
  let some p := SpectralRawFormula.parse w | throw (IO.userError "guarded word did not parse")
  let selector := p.names.idxOf ClauseFrontierSemantic.tag
  let bypass := p.names.idxOf 0
  ensure (selector < p.names.length && bypass < p.names.length && selector != bypass) "missing public port"
  let mut off := 0
  let mut on := 0
  for word in [:2^p.names.length] do
    if !word.testBit selector && p.formula.eval (fun i => word.testBit i.val) then
      if word.testBit bypass then on := on+1 else off := off+1
  return (off,on)

def main : IO Unit := do
  let mut cuts := 0
  for n in [:6] do
    let w := DefaultOrder.file n
    for cap in [none,some 0,some 4,some 8,some 48] do
      let raw := recover cap w
      ensure (raw.isSome == decide (0 < n)) "unexpected raw parity-chain decision"
      if let some cert := raw then
        ensure (BinarySATVerifier.accepts w cert) "recovered mask failed its public verifier"
      let fs := DefaultOrder.publicList cap n
      for v in [:2^n] do
        let x := fun i : Fin n => v.testBit i.val
        let odd := (List.range n).foldl (fun b i => b != v.testBit i) false
        ensure (accepts fs x == odd) "executed cut lost a public suffix"
        cuts := cuts+1
  let mut measured := 0
  let mut thresholds := #[]
  for n in [:8] do
    let M := 2^(n+1)
    for b in [false,true] do
      let counts ← denseCounts n b
      ensure (counts == (if b then 1 else 0,M)) "partial-trace fibers differ from the direct enumeration"
      measured := measured+counts.1+counts.2
    let threshold := ((List.range (M+1)).find? fun r => 2*M^r ≤ (M+1)^r).getD (M+1)
    ensure (M+1 ≤ 2*threshold && threshold ≤ M) "two-sided copy threshold outside proved bounds"
    if n < 3 then
      for r in [:threshold+1] do
        let mut seen := 0
        for tr in [:2^r] do
          let trueBits := (List.range r).countP tr.testBit
          if trueBits != r then seen := seen+M^trueBits
        ensure (seen+M^r == (M+1)^r) "direct transcript enumeration lost a legal outcome"
    thresholds := thresholds.push threshold
  IO.println s!"Checked {cuts} executed suffix readings over five caps and {measured} legal guarded settings. Exact minimum copies for 1–8 hidden bits: {thresholds}."

end ProjectionReadoutChecks

def main := ProjectionReadoutChecks.main
