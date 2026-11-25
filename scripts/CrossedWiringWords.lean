import PhysicalPnp.WiringCrossedControls
import PhysicalPnp.WiringTernaryRead

/-! Export the original crossed words, the curve result and the independent
ternary peeling outcome on the reduced data equations. -/
open PhysicalPnp SharingCircle WiringCrossed WiringCrossed.Controls

private def emit (tag : String) (ps : Program k) : IO Unit := do
  let w:=file ps
  let c:=coefficient ps
  let equations := (List.finRange (12*k)).map fun i=>
    (⟨i,rot (12*k) i,wires ps i⟩ : Triple (Fin (12*k)))
  let greedy := match WiringTernary.solve equations with
    | .witness _=>"witness" | .inconsistent=>"inconsistent" | .blocked=>"undecided"
  let bits:=String.mk (w.map fun b=>if b then '1' else '0')
  IO.println s!"{tag}\t{k}\t{c.val}\t{WiringCurve.Five.trace c}\t{greedy}\t{bits}"

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "Expected a maximum block count.")
  let some stop:=arg.toNat? | throw (IO.userError "Expected a natural block count.")
  emit "original-positive" (k:=1) (fun _=>positive)
  emit "original-negative" (k:=1) (fun _=>negative)
  for k in [2:stop+1] do
    emit "paired" (paired (fun i : Fin k => i.val%2==0))
    match k with
    | r+2 =>
      for b in [false,true] do
        emit (if b then "forced-yes" else "forced-no") (forced (fun i : Fin r=>i.val%2==0) b)
    | _=> pure ()
