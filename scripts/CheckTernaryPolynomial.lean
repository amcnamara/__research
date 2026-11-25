import PhysicalPnp.TernaryGridGraph
import PhysicalPnp.TernaryGridRaw
import PhysicalPnp.TernaryGridLocks

/-! Exact tests on actual clause bytes. The reference for seven-site boards
checks each of the 128 Boolean assignments independently of affine elimination. -/
open PhysicalPnp TernaryGridPolynomial

private def require (p : Bool) (message : String) : IO Unit :=
  unless p do throw (IO.userError message)

def main : IO Unit := do
  for sign in [false,true] do
    let base:=WiringResidue.base sign
    for mask in [:2^base.length] do
      let W:=base.zipIdx.filterMap fun (row,i)=>if mask.testBit i then some row else none
      let F:=WiringResidue.formula W
      let raw:=HistoryCNF.serialize F
      let expected:=(List.range 128).any fun z=>F.eval (fun i=>z.testBit i.val)
      require (run W==expected && rawRead raw==some expected) "A ternary coefficient disagrees with raw SAT."
      match search W with
      | some x=>require (expected && F.eval x) "Extracted field witness fails the physical Boolean formula."
      | none=>require (!expected) "Missed a positive seven-site file."
  for k in [:9] do
    let table:=contract (Locks.factors k)
    require (table.length==2^k) "Unexpected number of reduced coefficients on the replicated locks."
    let atPeak: Point k:=fun _=>1
    require (value table atPeak==2^k && value table (witness table)!=0) "Lost the unique nonzero grid value."
    require (rawRead (WiringResidue.emit (Locks.board k))==some true) "Raw lock reader failed."
  let emptyOK:=HistoryCNF.serialize ([] : Std.Sat.CNF (Fin 0))
  let emptyNo:=HistoryCNF.serialize ([[]] : Std.Sat.CNF (Fin 0))
  require (Graph.language emptyOK && !Graph.language emptyNo && !Graph.language [true]) "Raw graph polynomial control failed."
  IO.println "128 seven-site subwirings and nine replicated locks passed. The largest expanded table has 256 entries. Raw graph controls passed."
