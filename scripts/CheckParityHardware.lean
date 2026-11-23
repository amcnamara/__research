import PhysicalPnp.ParityGuardProgramReadout
import PhysicalPnp.ParityGuardFixedWord
import PhysicalPnp.ClausePinScan
import PhysicalPnp.ClauseTriplePinsBinary

/-! Program mounts of one or two units, then read each place on the
retained board. Check both one-bit files and the two-unit-clause control. -/

open PhysicalPnp
open LocalReferenceSpin (Formula)
open ParityGuardProgram (cache fromCache measure)

private def inspect (F : Formula n) (m : ℕ) (bitsExpected : ℕ) (threshold best : ℤ) : IO Unit := do
  let c := cache F
  let settings := fromCache c m
  let x := ClauseParityTrellis.minimizerVector F
  let active := measure c settings (Fin.cons true x.get)
  let inactive := measure c settings (Fin.cons false x.get)
  unless settings.size==bitsExpected && ParityGuardBinaryFormula.threshold n m==threshold &&
      active==best && decide (best+2 ≤ inactive) do
    throw (IO.userError s!"Unexpected board values: {settings.size} mounts, active {active}, inactive {inactive}")
  IO.println s!"{n} data sites, {m} clause slots, {settings.size} mounts, threshold {threshold}, minimum {active}, guard off at the same data {inactive}."

private def checkClamps : IO Unit := do
  let queries := ClauseTriplePins.positions 4 3
  let cutoff := ParityGuardBinaryFormula.threshold 4 4
  let mut tests := 0
  for mask in List.range 16 do
    let P (s : ClauseTriplePins.Position 4 3) := mask.testBit (queries.idxOf s)
    let F := ClauseTriplePins.formula P
    let c := cache F
    let bits := fromCache c 4
    for s in queries do
      let z := Fin.cons true (ClauseTriplePins.completion s.val)
      let energy := measure c bits z
      let scanned := ClausePinScan.solve (s.val.sort (·≤·)) F
      let present := P s
      unless energy==(cutoff+(if present then 8 else 0)) && scanned.value==(!present) &&
          decide (scanned.work ≤ 13*F.length) do
        throw (IO.userError s!"Incorrect physical or scanned clamp result on program {mask}")
      tests := tests+1
  unless tests==64 do throw (IO.userError "Incomplete clamp census")
  IO.println s!"{tests} physical clamp readings agreed with the clause scan on all 16 four-site programs."

def main : IO Unit := do
  let yes : Formula 1 := [[(0,true)],[(0,true)]]
  let no : Formula 1 := [[(0,true)],[(0,false)]]
  inspect yes 2 97 (-81) (-81)
  inspect no 2 97 (-81) (-73)
  let emptyFormula : Word := [false]
  let malformed : Word := [true]
  unless (SpectralRawFormula.parse emptyFormula).isSome && (SpectralRawFormula.parse malformed).isNone do
    throw (IO.userError "The two one-bit files did not exercise both branches of the parser")
  inspect (ClauseParityFixedInput.board emptyFormula) 36 16705 (-8929) (-8929)
  inspect (ClauseParityFixedInput.board malformed) 36 16705 (-8929) (-8921)
  checkClamps
