import PhysicalPnp.WiringProbeDecisionRaw

/-! Exercise the two whole files, including the single wire pulse that
first exposes their difference when row ten is given a new weight. -/
open PhysicalPnp
open WiringProbeExchange

example : (∃ weights : Fin 2 → Fin (12+23*3) → ZMod 9, DecisionCapacity.RawPreservesSAT weights) ∧
    ¬(∃ weights : Fin 2 → Fin (12+24*3) → ZMod 9, DecisionCapacity.RawPreservesSAT weights) ∧
     (∃ weights : Fin 3 → Fin (12+24*3) → ZMod 9, DecisionCapacity.RawPreservesSAT weights) := by
  simp only [DecisionCapacity.raw_capacity]
  decide

def main : IO Unit := do
  let yes := file true
  let no := file false
  let spike (i : Fin 12) (v : ℕ) : ZMod 9 := if v=key i then 1 else 0
  let tuned (i : ℕ) : ZMod 9 := if i=10 then 2 else nineWeights i
  let mut changed : List ℕ := []
  for i in List.finRange 12 do
    unless reply nineWeights yes (spike i)==reply nineWeights no (spike i) do
      throw (IO.userError s!"Shared weights distinguished wire {i.val}.")
    if reply tuned yes (spike i)!=reply tuned no (spike i) then
      changed := i.val :: changed
  unless changed.reverse == [2,3] && yes.length == no.length do
    throw (IO.userError "Unexpected changed columns or file lengths.")
  for b in [true,false] do
    let w := file b
    unless WiringNineReader.port_code w == some 0 do throw (IO.userError "Wrong standard phase.")
    let raw c t := Recovery.rawSample (Recovery.numericDigits (n:=12) (k:=2) (by decide)) w key c t
    let channels := List.finRange 2
    let trials := none :: (List.finRange 12).map some
    let mut table : List (Fin 2 × Option (Fin 12) × ZMod 9) := []
    for c in channels do
      for t in trials do
        let some r := raw c t | throw (IO.userError "A calibrated sample failed to parse.")
        table := (c,t,r) :: table
    let observed c t := ((table.find? (fun z => z.1==c && z.2.1==t)).map (fun z => z.2.2)).getD 0
    for i in List.finRange 12 do
      unless Recovery.source (SharingCircle.rot 12) (by decide) observed i == some ((wiring b).symm i) do
        throw (IO.userError s!"Wrong copy source for wire {i.val}.")
    unless DecisionCapacity.decideSamples (SharingCircle.rot 12) (by decide) observed == some b do
      throw (IO.userError "Boolean search on the measured table disagrees.")
    IO.println s!"{w.length} bits, standard phase 0, {table.length} calibrated readings recovered all 12 copy sources, Boolean search returned {b}."
  IO.println s!"Changing row 10 to weight 2 distinguished exactly the pulses on wires {changed.reverse}."
