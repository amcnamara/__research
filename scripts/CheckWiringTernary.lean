import PhysicalPnp.WiringTernaryControls

/-! Run with `lake env lean --run scripts/CheckWiringTernary.lean`. -/
open PhysicalPnp
open WiringTernary
open WiringResidue (Wiring base formula)

private def kind : Answer α→String
  | .inconsistent=>"inconsistent"
  | .blocked=>"blocked"
  | .witness _=>"witness"

private def auditWiring (name : String) (W : Wiring (Fin n)) : IO Unit := do
  let w:=HistoryCNF.serialize (formula W)
  let affine:=Finset.univ.filter (fun x : Point n=>affineOK W x)
  let boolean:=Finset.univ.filter (fun x : Fin n→Bool=>(formula W).eval x)
  let raw:=(WiringTernary.read w).map kind
  IO.println s!"{name}  bits={w.length}  affine={affine.card}  models={boolean.card}  typed={kind (solve W)}  raw={raw.getD "unsupported"}"

def main : IO Unit := do
  auditWiring "matched YES" (base true)
  auditWiring "matched NO" (base false)
  auditWiring "covered line" Fixtures.line
  auditWiring "positive stalled chart" Fixtures.stalled
  for n in [0,1,2,4,8,16] do
    let good:=batch (fun i : Fin n=>if i.val%2=0 then 1 else 2)
    let bad:=batch (fun i : Fin n=>if i.val+1=n then 0 else 1)
    let g:=(Sections.read good).isSome
    let b:=(Sections.read bad).isSome
    unless g && b==(n==0) do
      throw (IO.userError s!"readout disagreed at {n} sections")
    IO.println s!"sections={n}  bits={good.length}/{bad.length}  yes={g}  negative-last={b}"
