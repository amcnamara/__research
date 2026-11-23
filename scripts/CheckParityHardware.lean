import PhysicalPnp.ParityGuardProgramReadout
import PhysicalPnp.ParityGuardFixedWord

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
