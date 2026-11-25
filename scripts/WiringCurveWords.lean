import PhysicalPnp.WiringCurveControls

/-! Export checked mixed-wiring files for comparison with a solver that
reads the serialized clauses and has no access to the three-phase summary. -/
open PhysicalPnp PhysicalPnp.WiringCurve

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "Expected a positive number of block sizes.")
  let some sizes := arg.toNat? | throw (IO.userError "Expected a number of block sizes.")
  for r in [:sizes] do
    for mask in [:2^r] do
      for yes in [false,true] do
        let w := Blocks.file (Blocks.matched (fun i : Fin r=> mask.testBit i.val) yes)
        let c := Scan.coefficient w
        unless (Five.trace c != 0)==yes do throw (IO.userError "The raw reader disagrees with the fixture.")
        let bits := String.mk (w.map fun b => if b then '1' else '0')
        IO.println s!"{r+2}\t{mask}\t{yes.toNat}\t{bits}"
