import PhysicalPnp.WiringBooleanScalarDepthBudget

/-! Run the actual stored arithmetic circuits on every bit vector of
four small widths. Also exercise the last input of a padded 100-bit circuit. -/
open PhysicalPnp.WiringBooleanScalar
open PhysicalPnp.WiringBooleanScalar.Depth

private def check (r k : ℕ) : IO Unit := do
  let circuit := Balanced.reader r k
  for a in [:2^r] do
    let value := (circuit.run id (fun i => bit (a.testBit i.val))).get 0
    unless (value == 0) == (a == 0) do
      throw (IO.userError s!"Wrong scalar on assignment {a} of width {r}.")
  IO.println s!"All {2^r} assignments passed at width {r} and depth {k}."

def main : IO Unit := do
  check 0 0
  check 4 0
  check 8 1
  check 10 2
  let circuit := Balanced.reader 100 5
  let dark := (circuit.run id (fun _ => bit false)).get 0
  let last := (circuit.run id (fun i => bit (i.val==99))).get 0
  unless dark == 0 && last != 0 && circuit.multiplications == 62 && circuit.additions == 158 do
    throw (IO.userError "Wrong response or operation count at 100 flags.")
  IO.println "100 flags used 62 products and 158 additions or subtractions in five product layers."
