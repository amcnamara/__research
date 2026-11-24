import PhysicalPnp.ClauseTwoTerminalConflictRaw
import PhysicalPnp.ClauseTwoTerminalConflictStrip
import PhysicalPnp.ClauseTwoTerminalConflictTrace

/-! Compare physical path search with the three-choice specification and
validate emitted witnesses on the original binary files. -/
namespace TwoTerminalConflictChecks

open PhysicalPnp ClauseTwoTerminal Std.Sat

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def catalogs (atoms : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => atoms.flatMap fun c=>(catalogs atoms k).map (c::·)

private def physicalCensus : IO (ℕ×ℕ×ℕ) := do
  let ends : List (Fin 2) := [0,1]
  let arcs : List (Arc 2) := ends.flatMap fun s=>ends.map fun t=>⟨s,t⟩
  let switches : List (Contact 2) := arcs.flatMap fun l=>arcs.map fun r=>⟨l,r⟩
  let mut total := 0
  let mut yes := 0
  let mut maxVisits := 0
  for k in [:4] do
    for cs in catalogs switches k do
      for sink in ends do
        let p : Public:=⟨2,0,sink,cs⟩
        let ans:=Conflict.physical (Codec.encode p)
        check (ans.isSome == decide (p.target∈ClauseSyndrome.outputs p.board)) "incorrect physical decision"
        if let some ks:=ans then
          check (ClauseSyndrome.reading p.board ks == some p.target) "incorrect physical setting"
          yes:=yes+1
        let rep:=Conflict.report p
        maxVisits:=max maxVisits rep.nodes
        total:=total+1
  return (total,yes,maxVisits)

private def branchCensus : IO (ℕ×ℕ×ℕ×ℕ) := do
  let ends : List (Fin 3) := [0,1,2]
  let arcs : List (Arc 3) := ends.flatMap fun s=>ends.map fun t=>⟨s,t⟩
  let switches : List (Contact 3) := arcs.flatMap fun l=>arcs.map fun r=>⟨l,r⟩
  let mut verified:=0
  let mut rescued:=0
  let mut ruledOut:=0
  let mut maxVisits:=0
  for cs in catalogs switches 2 do
    let p : Public:=⟨3,0,2,cs⟩
    let r:=Conflict.report p
    let ans:=r.value.map (Conflict.setting p)
    check (ans.isSome == decide (p.target∈ClauseSyndrome.outputs p.board)) "incorrect branch decision"
    if let some ks:=ans then
      check (ClauseSyndrome.reading p.board ks == some p.target) "incorrect branch witness"
    if r.nodes>1 then
      if ans.isSome then rescued:=rescued+1 else ruledOut:=ruledOut+1
    maxVisits:=max maxVisits r.nodes
    verified:=verified+1
  return (verified,rescued,ruledOut,maxVisits)

private def checkRaw (w : Word) : IO Bool := do
  let p:=HistoryCNF.binarySATLanguage w
  let ans:=Conflict.raw w
  check (p==ans.isSome) "incorrect raw verdict"
  if let some mask:=ans then check (BinarySATVerifier.accepts w mask) "incorrect original certificate"
  return p

private def rawCensus : IO (ℕ×ℕ) := do
  let lits : List (Fin 2×Bool):=[(0,false),(0,true),(1,false),(1,true)]
  let rows : List (CNF.Clause (Fin 2)) := [[]]++lits.map ([·])++lits.flatMap (fun a=>lits.map (fun b=>[a,b]))
  let forms : List (CNF (Fin 2)) := [[]]++rows.map ([·])++rows.flatMap (fun a=>rows.map (fun b=>[a,b]))
  let mut yes:=0
  for f in forms do
    if ←checkRaw (HistoryCNF.serialize f) then yes:=yes+1
  for w in [[],[true],[false,false],BinarySATRaw.code [[([true],true)],[([true,false],false)]]] do
    discard <| checkRaw w
  return (forms.length,yes)

def main : IO Unit := do
  let (count,yes,visits) ← physicalCensus
  let (triples,rescued,no,deepest) ← branchCensus
  let (files,sat) ← rawCensus
  IO.println s!"{count} physical records, {yes} compatible, at most {visits} path searches on two junctions."
  IO.println s!"{triples} three-junction tables; {rescued} yes and {no} no found after branching, at most {deepest} searches."
  IO.println s!"{files} canonical raw SAT files, {sat} accepted; four malformed or alias controls."
  for m in [1,4,12,32] do
    let p:=Conflict.strip m 0 (Fin.last (m*2))
    let r:=Conflict.report p
    check (r.value.isNone && r.nodes==3) "strip obstruction failed"
    IO.println s!"{m} genuine switches, {p.width} junctions, {r.nodes} searches, {r.probes} directed-record probes."

end TwoTerminalConflictChecks

def main := TwoTerminalConflictChecks.main
