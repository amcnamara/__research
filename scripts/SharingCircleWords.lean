import PhysicalPnp.SharingCircleNative

/-! Emit each actual raw SAT file on one line with its circumference and
checked native-reader answer. The Python baseline consumes these lines. -/

open PhysicalPnp.SharingCircle

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "Expected the number of circumference pairs")
  let some count := arg.toNat? | throw (IO.userError "Expected a natural number")
  for r in List.range count do
    for yes in [false,true] do
      let w := matched r yes
      let observed := Reader.read w
      unless observed == yes do
        throw (IO.userError "Unexpected answer from the fixed scanner")
      let bits := String.mk (w.map (fun b => if b then '1' else '0'))
      IO.println s!"{3*r+3}\t{observed.toNat}\t{bits}"
