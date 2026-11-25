import PhysicalPnp.WiringResidueReader
import PhysicalPnp.WiringResidueConnectedShape
import PhysicalPnp.WiringResiduePrecision

/-! Run with `lake env lean --run scripts/CheckWiringResidue.lean`.
The small controls enumerate assignments on the numerical variables of the
actual serialized triples, independently of the product-count theorem. -/
open PhysicalPnp
open WiringResidue

private def expect (p : Bool) (why : String) : IO Unit :=
  unless p do throw (IO.userError why)

private def enumerate (W : Wiring (Fin k×Fin d)) : ℕ :=
  (Finset.univ.filter (fun a : Fin (k*d)→Bool=>(numbered W).eval a)).card

def main : IO Unit := do
  for k in [1,2,3,10] do
    let x:=word k true
    let y:=word k false
    let xc:=Connected.word k true
    let yc:=Connected.word k false
    expect (x.length==y.length && xc.length==yc.length) "Paired sizes differ"
    expect (structural x && !structural y && structural xc && !structural yc) "Raw prefix reader disagreed"
    expect (x.take 8==header true && y.take 8==header false &&
      xc.take 8==header true && yc.take 8==header false) "First eight bits changed"
    expect ((List.finRange k).all (fun i=>(List.finRange 13).all (fun j=>
      let target:=if j==5 || j==6 || j==8 then 2 else 3
      hits (Connected.wiring k true) (i,j)==target && hits (Connected.wiring k false) (i,j)==target)))
      "Connected port incidence changed"
    IO.println s!"{k} copies: {x.length} bits disjoint, {xc.length} bits connected; expected models {5^k} / 0"
  for b in [false,true] do
    let one:=enumerate (copies 1 b)
    let two:=enumerate (copies 2 b)
    let joined:=enumerate (Connected.wiring 1 b)
    expect (one==(if b then 5 else 0) && two==one^2 && joined==one) "Direct model census disagreed"
    let p:Probe 2 7:=⟨{0},fun x=>∏i,if x i 4 then 1 else 0⟩
    let few:=numberedReadout (copies 2 b) p
    let all_:=numberedReadout (copies 2 b) (mark 2)
    expect (few==0 && all_==(if b then 1 else 0)) "Direct modular readouts disagreed"
    IO.println s!"mode {b}: direct finite models {one}, {two}, {joined}; one-copy pin / two-copy pins = {few.val} / {all_.val} mod 5"
