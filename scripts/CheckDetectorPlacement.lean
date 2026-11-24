import PhysicalPnp.DetectorPlacementAccuracy
import PhysicalPnp.DetectorPlacementAdaptive
import PhysicalPnp.DetectorPlacementPreparationRaw
import PhysicalPnp.DetectorPlacementFractional
import PhysicalPnp.DetectorPlacementKinetics
import PhysicalPnp.DetectorPlacementNeighborhood
import PhysicalPnp.DetectorPlacementReversible

/-! Exhaust physical layouts and compare their optimal distinguishability
and number of perfect installations with independent SAT truth tables. -/
namespace PlacementChecks

open PhysicalPnp Std.Sat DetectorPlacement DetectorPlacementMeasurement

private def check (passed : Bool) (reason : String) : IO Unit :=
  unless passed do throw (IO.userError reason)

private def sites (n : ℕ) : List (Site n) :=
  [anchor,beacon] ++ (List.finRange n).flatMap (fun i=>[signal (i,false),signal (i,true)])

private def runCase (F : CNF (Fin n)) : IO ℕ := do
  let pulses := padded F
  let legal := (List.range (2^n)).countP (fun z=>F.eval fun i=>z.testBit i.val)
  let choices := (sites n).sublists.map List.toFinset
  let mut minimum := 2*n+3
  let mut leastMissed := pulses.length
  let mut perfect := 0
  for S in choices do
    let lost := missed pulses S
    if lost=0 then minimum := min minimum S.card
    if S.card≤n+1 then
      leastMissed := min leastMissed lost
      if lost=0 then perfect := perfect+1
  check (perfect == legal) "perfect sensor layouts and witnesses differ"
  check (minimum == n+(if legal>0 then 1 else 2)) "incorrect installation cost"
  check (leastMissed == (if legal>0 then 0 else 1)) "best detector has incorrect acceptance gap"
  check ((List.ofFn (fun i : Fin pulses.length=>emit F ((slotEquiv F).symm i))) == pulses)
    "fair addresses and physical pulses disagree"
  check ((pulses.all (fun p=>decide p.Nonempty)) && pulses.length≤2*(patterns F).length)
    "empty light pulse or excessive source size"
  let w := HistoryCNF.serialize F
  check ((decides w) == decide (legal>0)) "raw SAT and sensor choice disagree"
  return choices.length

private def siteNumber : Site n → ℕ
  | .inr false => 0
  | .inr true => 1
  | .inl (i,b) => 2+2*i.val+b.toNat

private def checkSource (w : Word) : IO ℕ := do
  let some p := SpectralRawFormula.parse w | throw (IO.userError "example should parse")
  for seed in Transmission.assignments (seedBits p.formula) do
    let bits := List.ofFn seed
    let actual := Preparation.raw w bits
    let some pulse := actual.value | throw (IO.userError "address was rejected")
    check (pulse.arity == p.names.length && pulse.sites.length == pulse.sites.toFinset.card)
      "output pulse used the wrong names or repeated a site"
    check ((pulse.sites.map siteNumber).toFinset == (emit p.formula seed).image siteNumber)
      "materialized raw pulse differs from the addressed pattern"
    check (actual.work≤180*(w.length+1)^3) "preparation exceeded the indexed bound"
  check (((Preparation.raw w []).value.isNone) &&
    ((Preparation.raw w (List.replicate (seedBits p.formula+1) false)).value.isNone))
    "source accepted a short or overlong address"
  return (padded p.formula).length

private def equilibrium : IO Unit := do
  let F : CNF (Fin 2) := [[(0,true)],[(1,true)]]
  let ps := padded F
  let candidates := ((sites 2).sublists.map List.toFinset).filter (fun S => S.card≤3)
  let losses := candidates.map (missed ps)
  check (losses.count 0 == 1 && losses.count 1 ≥ 4) "ground or first-loss population differs"
  -- At q=1/D, multiplying all Boltzmann weights by D^M gives exact integers.
  for D in [2,64] do
    let total := (losses.map (fun u => D^(ps.length-u))).sum
    let atLeastHalf := decide (total ≤ 2*D^ps.length)
    check (atLeastHalf == (D == 64)) "thermal population disagrees with the certified thresholds"
  let stuck := spare (fun _ : Fin 2=>false)
  let before := missed ps stuck
  let lossesAfter := (sites 2).filterMap (fun i=>
    let next := Trap.toggle stuck i
    if next.card≤3 then some (missed ps next) else none)
  check (before==1 && lossesAfter.length==3 && lossesAfter.count 2==2 && lossesAfter.count 6==1)
    "unexpected exits from the one-site trap"
  let moveChance : ℚ := (lossesAfter.map (fun u=>(1/64 : ℚ)^(u-before))).sum / (sites 2).length
  check (moveChance==(2*(1/64 : ℚ)+(1/64)^5)/6) "uniform Metropolis proposal has the wrong escape probability"
  IO.println "The six possible single-site proposals give exact one-step escape probability (2/64 + 1/64^5)/6 from the wrong beacon layout at single-miss weight 1/64."
  let board := DetectorPlacementFractional.board
  let bps := padded board
  let minLoss := (candidates.map (missed bps)).foldl min bps.length
  check (bps.length==8 && minLoss==1) "fractional board failed to attain its physical seven-eighths gap"
  IO.println s!"The unique two-bit example has {losses.count 1} layouts missing one pulse. At single-miss weight 1/2 its equilibrium success is below one half, and at weight 1/64 it is at least one half."

private def checkWorkspace : IO Unit := do
  let mut runs := 0
  for target in Transmission.assignments 4 do
    let gates := Reversible.program target
    check (gates.length == 9) "known-target drive has the wrong length"
    for x in Transmission.assignments 4 do
      let mut state := Reversible.clean x
      for gate in gates do
        let next := Reversible.act gate state
        check (Neighborhood.distance (Reversible.visible state) (Reversible.visible next) ≤ 2)
          "a reversible gate changed too many sensors"
        state := next
      check (state.1 && List.ofFn state.2.1==List.ofFn target && List.ofFn state.2.2==List.ofFn x)
        "reversible drive lost the target or the initial signs"
      runs := runs+1
  let reference : Pattern 3 := layout (fun i=>i.val==1)
  let all := (sites 3).sublists.map List.toFinset
  let near := all.countP fun S => S != reference && Neighborhood.distance S reference≤2
  check (near==8+Nat.choose 8 2) "punctured sensor neighborhood has the wrong size"
  let gateCount := 202+Nat.choose 202 2
  let bits := (List.range 101).find? (fun b=>decide (2^99≤2^b*1000000*gateCount))
  check (gateCount==20503 && bits==some 65) "100-variable hidden-memory calibration failed"
  IO.println s!"Replayed {runs} reversible nine-stage drives, including the stored initial signs. The 100-variable two-site boundary has {gateCount} candidate predecessors and its million-update memory threshold is {bits.getD 0} bits."

def main : IO Unit := do
  let rows : List (CNF.Clause (Fin 2)) :=
    [[(0,true)],[(0,false)],[(1,true)],[(1,false)],[(0,true),(1,true)],[(0,false),(1,false)],
     [(0,false),(0,true)],[(1,false),(1,false)]]
  let mut cases := 0
  let mut layouts := 0
  for mask in [:256] do
    let F := rows.zipIdx.filterMap (fun (r,i)=>if mask.testBit i then some r else none)
    layouts := layouts + (← runCase F)
    cases := cases+1
  for F in ([[],[[]],[[],[]]] : List (CNF (Fin 0))) do
    layouts := layouts + (← runCase F)
    cases := cases+1
  let repeatRow : CNF (Fin 1) := [[(0,true)],[(0,true)],[(0,false)]]
  layouts := layouts + (← runCase repeatRow)
  check (!decides []) "malformed input accepted"
  IO.println s!"Compared {layouts} installed-site subsets on {cases+1} formulas with independent truth tables. Checked optimal sites, best gaps, witness counts and fair binary addressing."
  let mut addresses := 0
  for F in ([[],[[]],rows,[(rows[0]!), (rows[0]!)]] : List (CNF (Fin 2))) do
    addresses := addresses + (←checkSource (HistoryCNF.serialize F))
  check ((Preparation.raw [] []).value.isNone) "source accepted a malformed file"
  IO.println s!"Verified {addresses} raw fair-address pulses including padding and duplicates."
  equilibrium
  checkWorkspace
  for valence in [false,true] do
    let F : CNF (Fin 1) := [[(0,true)],[(0,valence)]]
    let file := HistoryCNF.serialize F
    IO.println s!"Example {valence}: {file.length} input bits, {(padded F).length} source pulses, {if decides file then 2 else 3} sensors for certainty."

end PlacementChecks

def main := PlacementChecks.main
