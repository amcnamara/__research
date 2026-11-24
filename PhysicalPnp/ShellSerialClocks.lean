import PhysicalPnp.ShellSerialOffsets
import PhysicalPnp.ShellSerialPrepared

/-! Native parameters for the complete mesh sweep. Counting starts at the
public delimiter, including for verification with a nonempty certificate. -/

namespace PhysicalPnp.ShellSerial.Native

noncomputable def parameters (d : ℕ) (size time : Polynomial ℕ) : Reg d → Polynomial ℕ
  | .head | .begin => (size+2)^d
  | .endPos => (size+2)^d + (size+2)^d
  | .tap j => portPosition d size (portIndex d j)
  | .elapsed => 0
  | .limit => time

theorem parameters_eq (d : ℕ) (size time : Polynomial ℕ) (n : ℕ) :
    (fun r => (parameters d size time r).eval n) =
      positions (grid d (size.eval n)) (time.eval n) 0 0 (fun _ => 0) := by
  funext r
  cases r <;> simp [parameters, positions, grid, portPosition_eval, volume, stride]

noncomputable def sweepClock (d : ℕ) (size time : Polynomial ℕ) : Polynomial ℕ :=
  time * (2 * ((size+2)^d * Polynomial.C (d*2+2)) + 3) + 2

theorem sweepClock_eq (d : ℕ) (size time : Polynomial ℕ) (n : ℕ) :
    (sweepClock d size time).eval n = ticks d (size.eval n) (time.eval n) := by
  simp [sweepClock, ticks, roundCost, volume]

end PhysicalPnp.ShellSerial.Native
