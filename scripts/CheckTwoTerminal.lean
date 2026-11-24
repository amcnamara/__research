import PhysicalPnp.ClauseTwoTerminalTicket
import PhysicalPnp.ClauseTwoTerminalAveraging
import PhysicalPnp.ClauseTwoTerminalConstruction
import PhysicalPnp.ClauseSyndromeDeficient

/-! Test the standalone byte format, original SAT recovery, integer first
moments and the switch-label component table on the actual emitted records. -/
namespace TwoTerminalChecks

open PhysicalPnp ClauseTwoTerminal Std.Sat

private def check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

private def one (w : Word) : IO Bool := do
  let public := translate w
  let answer := machine public
  let expected := HistoryCNF.binarySATLanguage w
  check (answer.isSome == expected) "standalone board gave the wrong verdict"
  let out := read w
  check (out.isSome == expected) "wrong original raw SAT decision"
  if let some mask := out then check (BinarySATVerifier.accepts w mask) "original verifier rejected witness"
  if let some p := Codec.parse public then
    check (Codec.encode p == public && p.proper) "published endpoints failed roundtrip or degree check"
    check (public.length ≤ 12*(w.length+1)^2) "published encoding exceeded its bit bound"
  if let some ks := answer then
    let cert := Ticket.bits ks
    check (Ticket.check public cert && cert.length ≤ public.length) "short switch ticket failed"
    check (!Ticket.check public (true::true::cert)) "reserved control bits accepted"
  return expected

private def census : IO (ℕ × ℕ) := do
  let lits : List (Fin 2 × Bool) := [(0,false),(0,true),(1,false),(1,true)]
  let rows : List (CNF.Clause (Fin 2)) := [[]] ++ lits.map ([·]) ++ lits.flatMap (fun a=>lits.map (fun b=>[a,b]))
  let inputs : List (CNF (Fin 2)) := [[]] ++ rows.map ([·]) ++ rows.flatMap (fun a=>rows.map (fun b=>[a,b]))
  let mut yes := 0
  for f in inputs do
    if ← one (HistoryCNF.serialize f) then yes := yes+1
  return (inputs.length,yes)

private def means : IO (ℕ × ℕ × ℕ × ℕ) := do
  let f := Current.square
  let p := publish f
  let a := Current.first 3 (order f)
  let b := Current.second 3 (order f) (Current.keepFirstTwo f)
  check (a.length == p.switches.length && b.length == p.switches.length) "wrong current frame length"
  check ((machine (Codec.encode p)).isNone) "four contradictory clauses accepted"
  for j in List.finRange p.width do
    let observed := Current.reading p.switches a j + Current.reading p.switches b j
    check (observed == 2*Current.through ⟨p.source,p.sink⟩ j) "incorrect mean junction current"
  let obs := ClauseSyndrome.Deficient.forbidden p.board
  check (obs.length == 6) "square label components changed"
  return (p.width,p.switches.length,(Codec.encode p).length,obs.length)

def main : IO Unit := do
  let (files,yes) ← census
  let cases := [[],[true],BinarySATRaw.code [[([true],true),([true,false],false)]],
    BinarySATRaw.code [[([true],true)],[([true,false],false)]]]
  for w in cases do discard <| one w
  let bad : Public := ⟨1,0,0,[]⟩
  check ((Codec.parse (Codec.encode bad)).isSome && (machine (Codec.encode bad)).isNone)
    "invalid coincident terminals admitted"
  let (width,slots,bytes,holes) ← means
  IO.println s!"Checked {files} two-variable SAT files ({yes} satisfiable), four malformed or aliased cases, and physical tickets. The four-clause contradiction has {width} junctions, {slots} switches, {bytes} panel bits and {holes} deficient label groups. Both integer frames give the exact required mean at every junction."

end TwoTerminalChecks

def main := TwoTerminalChecks.main
