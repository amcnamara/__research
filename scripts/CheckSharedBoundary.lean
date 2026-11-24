import PhysicalPnp.ClauseSyndromeCutProductDirectory
import PhysicalPnp.ClauseTwoTerminalSharedBoundary
import PhysicalPnp.ClauseTwoTerminalRankTrials

namespace SharedBoundaryChecks

open PhysicalPnp ClauseSyndrome ClauseTwoTerminal

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def midpoint : IO Unit := do
  let cs:=Cut.Order.batch 2
  let directory:=Cut.Product.survey ∅ cs.reverse
  check (directory.value==some Finset.univ && directory.calls==2) "Unsorted endpoint records failed survey"
  check ((Cut.Product.survey ∅ (cs++cs)).value.isNone) "Overlap was accepted as a product"
  let keys:=(Cut.atCut cs cs ∅).rows.map Cut.Entry.key
  let mut positive:=0
  for s in (List.finRange 8).sublists.map List.toFinset do
    let bits:=Vector.ofFn (fun i=>decide (i∈s))
    let out:=Cut.Product.atMidpoint 2 bits
    check (out.tape.isSome==keys.contains s && out.probes≤8) "Direct midpoint query differs from the table"
    if let some ks:=out.tape then
      check (reading cs ks==some s && reading (cs++cs) (ks++ks)==some ∅) "Midpoint witness failed replay"
      positive:=positive+1
  check (positive==9) "Expected nine reachable keys"
  let large:=Cut.Product.atMidpoint 24 (Vector.replicate (24*4) false)
  check (large.tape.isSome && large.tests==24 && large.probes==96) "Large fixed-order product scan failed"
  IO.println "All 256 midpoint queries agreed with the explicit table; nine returned replayable histories."
  IO.println "At 24 switches the all-zero query used 96 probes for a table with 282429536481 possible rows."

private def allRows : List Pins.Row := do
  let a←[false,true]; let b←[false,true]; let c←[false,true]; let d←[false,true]
  return ⟨a,b,c,d⟩

private def boundaryWords : ℕ→List (List Pins.Row)
  | 0=>[[]]
  | n+1=>
    let tail:=boundaryWords n
    allRows.flatMap (fun z=>tail.map (z::·))

private def tally (P : Public) (file : Word) : IO (ℕ×ℕ×ℕ) := do
  let mut localHits:=0
  let mut parityHits:=0
  let mut shared:=0
  let some p:=SpectralRawFormula.parse file | throw (IO.userError "Malformed raw control")
  for z in boundaryWords P.switches.length do
    let switches:=Pins.localRead z
    let currents:=Pins.flux P.switches z
    let parity:=currents.value==some P.target
    check (switches.calls≤z.length && currents.calls==4*z.length) "Incorrect fragment probe counts"
    if parity then parityHits:=parityHits+1
    if let some ks:=switches.value then
      localHits:=localHits+1
      if parity then
        check (reading P.board ks==some P.target) "Common pin word failed on the original physical records"
        let mask:=ClauseMatchedPairs.Syndrome.mask file p (assignment p.formula ks)
        check (BinarySATVerifier.accepts file mask) "Common pin word failed on the original SAT spelling"
        shared:=shared+1
  return (localHits,parityHits,shared)

def main : IO Unit := do
  midpoint
  for sign in [false,true] do
    let w:=Rank.unitFile 0 sign
    let some P:=Codec.parse (translate w) | throw (IO.userError "Translated unit panel failed to parse")
    check (P.switches.length==4 && P.width==7) "Unexpected public panel geometry"
    let (switches,parities,both)←tally P w
    check (switches==81 && parities==512 && both==(if sign then 2 else 0)) "Different exact common-boundary census"
    IO.println s!"Final unit sign {sign}: {switches} locally legal words, {parities} parity words, {both} shared."

end SharedBoundaryChecks

def main:=SharedBoundaryChecks.main
