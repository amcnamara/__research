import PhysicalPnp.ClauseTwoTerminalMultiplicityRoots

/-! Enumerate the actual three settings of every contact on small panels.
Run both pin readers, then compare the totals and every directly observed
root-assignment fiber with the proved occurrence formula. -/
namespace TwoTerminalMultiplicityChecks

open PhysicalPnp ClauseTwoTerminal Multiplicity Pins ClauseSyndrome

private def settings : ℕ→List (List Choice)
  | 0=>[[]]
  | n+1=>[Choice.off,.left,.right].flatMap fun a=>(settings n).map (a::·)

private def assignments : (n : ℕ)→List (Fin n→Bool)
  | 0=>[Fin.elim0]
  | n+1=>[false,true].flatMap fun b=>(assignments n).map (Fin.cons b)

private def inspect (label : String) (F : LocalReferenceSpin.Formula n) : IO Unit := do
  let some P := Codec.parse (Codec.encode (publish F)) | throw (IO.userError "panel parse failed")
  let accepted := ((settings P.switches.length).map (List.map mark)).filter fun rows=>
    (localRead rows).value.isSome && (flux P.switches rows).value == some P.target
  let mut total:=0
  for a in assignments n do
    let seen:=accepted.countP fun rows=>(List.finRange n).all fun i=>rootBit rows i.succ.val == a i
    let want:=if F.eval a then 2*2^(F.flatten.countP (fun l=>a l.1 == l.2)-F.length) else 0
    unless seen==want do throw (IO.userError s!"{label} root fiber {seen} versus {want}")
    total:=total+want
  unless accepted.length==total do throw (IO.userError s!"{label} total mismatch")
  IO.println s!"{label} yielded {total} common words."

def main : IO Unit := do
  let cases : List (String × LocalReferenceSpin.Formula 2) :=
    [("Empty formula",[]),("Empty clause",[[]]),("One unit",[[(0,true)]]),
     ("X or X or Y",[[(0,true),(0,true),(1,true)]]),
     ("Opposite units",[[(0,true)],[(0,false)]]),
     ("Two repeated pairs",[[(0,true),(0,true)],[(1,false),(1,false)]])]
  for (label,F) in cases do inspect label F

end TwoTerminalMultiplicityChecks

def main := TwoTerminalMultiplicityChecks.main
