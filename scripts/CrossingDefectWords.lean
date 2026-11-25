import PhysicalPnp.WiringCrossingDefectFamily
import PhysicalPnp.WiringNinePhasePort
import PhysicalPnp.WiringIntegralControl

/-! Emit the actual binary SAT inputs for the independent affine and
graph comparison. One natural argument is the largest family index. -/
open PhysicalPnp.WiringCrossingDefect

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "Expected one family index.")
  let some last := arg.toNat? | throw (IO.userError "Expected a natural family index.")
  for j in [:last+1] do
    for b in [false,true] do
      for (tag,w) in [("three",file j b),("nine",PhysicalPnp.WiringNinePhase.file j b),
          ("integer",PhysicalPnp.WiringIntegralControl.file j b)] do
        let bits := String.mk (w.map (fun bit => if bit then '1' else '0'))
        IO.println s!"{tag}\t{side j}\t{b}\t{bits}"
