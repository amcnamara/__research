import PhysicalPnp.SingleRailCertificate
import PhysicalPnp.WiringGroundReadout
import PhysicalPnp.WiringCrossedNamesSpelling
import PhysicalPnp.WiringStreamParse

/-! Inspect the literal bytes of every compiled file. The negative verdict
comes from the source SAT check and the proved reduction; the signed
assignment is checked separately against every numerical row. -/
open PhysicalPnp

private def raw (F : Std.Sat.CNF ℕ) : Word := BinarySATRaw.code (WiringCrossedNames.spelling 0 F)

private def check (w : Word) (expect : Bool) (label : String) : IO Unit := do
  unless HistoryCNF.binarySATLanguage w==expect do throw (IO.userError "Unexpected source verdict.")
  let n := SingleRailSAT.stations w
  let p := SingleRailSAT.program w
  let x := SingleRailSAT.dataTable w
  let mut bad := 0
  let mut energy : ℤ := 0
  for i in List.finRange n do
    let value := x.get i
    let j := SharingCircle.rot n i
    unless p.symm (p i)==i && i != j && j != p i && i != p i &&
        value+x.get j+x.get (p i)==1 && -1≤value && value≤2 do
      throw (IO.userError "Reduced junction, permutation or amplitude failed.")
    if value<0 || value>1 then bad := bad+1
    energy := energy+value^2
  unless 3*energy == n+6*(bad:ℤ) do throw (IO.userError "Four-level energy identity failed.")
  let target := SingleRailSAT.file w
  let some G := WiringStreamParse.read target | throw (IO.userError "Compiled bytes did not parse.")
  let z := SingleRailSAT.nameTable x
  let value (j : ℕ) := (z.toArray[j]?).getD 100
  let rows := WiringNinePhase.Raw.equations G
  unless rows.length==3*n && rows.all (fun r => r.length==3 && (r.map value).sum==1) &&
      z.toArray.all (fun v => -1≤v && v≤2) do throw (IO.userError "Numerical file certificate failed.")
  let booleanReference := G.eval (fun j => decide (value j=1))
  unless booleanReference==(bad==0) do throw (IO.userError "Boolean reference and defect count disagree.")
  unless expect || bad>0 do throw (IO.userError "Unsatisfiable source has a Boolean signed reference.")
  IO.println s!"{label}, source={w.length} bits, SAT={expect}, stations={n}, target={target.length} bits, signed rows={rows.length}, reference energy={energy}, non-Boolean data wires={bad}."

def main : IO Unit := do
  check (raw []) true "Empty formula"
  check (raw [[(7,false)],[(7,false)]]) true "Equal negative units"
  check (raw [[(7,true)],[(7,false)]]) false "Opposing units"
  check [] false "Malformed word"
