import PhysicalPnp.WiringAdaptiveProbeConnected
import PhysicalPnp.WiringAdaptiveProbeReliability

/-! Run with `lake env lean --run scripts/CheckWiringAdaptiveProbe.lean`.
Every physical sample below uses the parser on an actual binary input file. -/
open PhysicalPnp
open WiringAdaptiveProbe

namespace WiringAdaptiveProbeTest

def assignments (n : ℕ) : List (Fin n → Bool) :=
  (List.range (2^n)).map (fun a i => a.testBit i.val)

def direct (rail p : SharingCircle.Order n) : Bool :=
  (assignments n).any (fun a => (List.finRange n).all
    (fun i => (a i).toNat + (a (rail i)).toNat + (a (p i)).toNat == 1))

def permutations : List (SharingCircle.Order 3) :=
  [Equiv.refl _,SharingCircle.rot 3,(SharingCircle.rot 3).symm,
    Equiv.swap 0 1,Equiv.swap 1 2,Equiv.swap 0 2]

def run : IO Unit := do
  let rail := SharingCircle.rot 3
  let address := WiringProbeExchange.DecisionCapacity.address 3
  let cap : 3≤9^1 := by decide
  let mut histories : List (List (Option Digit)) := []
  let mut smallSAT := 0
  for p in permutations do
    let w := SharingCircle.word rail p
    let r := capture cap address w
    if r.toList.any Option.isNone || histories.contains r.toList then
      throw (IO.userError "The permutation table has an erasure or a repeated history.")
    histories := r.toList :: histories
    for i in List.finRange 3 do
      unless WiringProbeExchange.Recovery.source rail cap (observed r) i == some (p.symm i) do
        throw (IO.userError "Inverse reconstruction failed.")
    let want := direct rail p
    unless WiringProbeExchange.DecisionCapacity.decideSamples rail cap (observed r) == some want do
      throw (IO.userError "The stored record and exhaustive Boolean verdict disagree.")
    if want then smallSAT := smallSAT+1
  unless histories.length==6 && smallSAT==4 do
    throw (IO.userError "Unexpected three-station census.")
  IO.println s!"3 stations: {histories.length} permutations, 6 distinct four-reading histories, {smallSAT} SAT."

  let dial : Setting := ⟨fun i => i,fun j => if j=WiringProbeExchange.DecisionCapacity.address 9 0 then 1 else 0⟩
  let mut positions : List Digit := []
  for j in List.finRange 9 do
    let some r := read dial (SharingCircle.word (SharingCircle.rot 9) (Equiv.swap 0 j)) |
      throw (IO.userError "A transposition produced no dial value.")
    if !positions.contains r then positions := r :: positions
  unless positions.length==9 do throw (IO.userError "One fixed nine-station pulse failed to reach every digit.")
  IO.println "9 stations: a single fixed pulse reached all 9 digits on 9 transpositions."

  let arbitrary : Setting := ⟨fun i => ((i*i+2*i+5)%9 : ℕ),fun j => ((j/3+j*j+1)%9 : ℕ)⟩
  let offset := SingleRail.offset (Disjointness.rail 2) arbitrary
  let mut connectedBits := 0
  let mut tested := 0
  let mut live := 0
  let mut digits : List Digit := []
  for x in assignments 2 do
    for y in assignments 2 do
      let file := Disjointness.file x y
      let want := direct (Disjointness.rail 2) (Disjointness.copies x y)
      let tree := (Disjointness.sequence 2 id).run (meter file)
      unless tree == want && Disjointness.scan 2 file == want do
        throw (IO.userError "The two-pulse reader disagrees with the exhaustive truth table.")
      for obs in (Disjointness.record 2 file).toList do
        let some d := obs | throw (IO.userError "The block pulse had no raw response.")
        if !digits.contains d then digits := d :: digits
      let cyclic := Connected.file x y
      if tested==0 then connectedBits := cyclic.length
      unless cyclic.length == connectedBits && (Connected.reader 2).run (meter cyclic)==want do
        throw (IO.userError "The cyclic pulse verdict or matched raw lengths disagree.")
      unless read arbitrary cyclic == some (meter file (SingleRail.restrict 12 arbitrary)+offset) do
        throw (IO.userError "The calibrated single-rail reading differs from its old-rail simulation.")
      tested := tested+1
      if want then live := live+1
  unless tested==16 && live==9 && digits.length==3 && [0,7,8].all (fun d => digits.contains d) do
    throw (IO.userError "Unexpected two-block disjointness census.")
  IO.println s!"12 stations, 2 independent blocks: {tested} files, {live} SAT, 7 UNSAT; block digits 7, 8, 0."
  IO.println s!"84 stations, fixed cyclic rail: all {tested} files have {connectedBits} bits; 9 SAT, 7 UNSAT, all calibrated readings agree."
  for b in [false,true] do
    let w := WiringProbeExchange.file b
    unless decideWord (SharingCircle.rot 12) (k:=2) (by decide)
        (WiringProbeExchange.DecisionCapacity.address 12) w == some b do
      throw (IO.userError "The 26-reading decoder failed on the matched raw pair.")
  let empty := SharingCircle.word (SharingCircle.rot 0) (Equiv.refl _)
  unless decideWord (SharingCircle.rot 0) (k:=0) (by decide)
      (WiringProbeExchange.DecisionCapacity.address 0) empty == some true do
    throw (IO.userError "The empty calibrated circuit should accept.")
  IO.println "Matched 12-station exchange files: 26 serial readings each, false/true recovered. Empty circuit: 0 readings, SAT."

end WiringAdaptiveProbeTest

def main := WiringAdaptiveProbeTest.run
