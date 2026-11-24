import PhysicalPnp.ClauseTwoTerminalReplica

/-! Independently evaluate the finite spin sum on each parsed public file.
The factors have values −1, 1 or 3. Equal contact records share a stored
multiplicity. Compare these exact readings with direct tape counts on the
smallest instance, then run the full finite-difference model counter. -/
namespace TwoTerminalReplicaChecks

open PhysicalPnp ClauseTwoTerminal ReplicaFiles

private def spinReading (w : Word) : ℕ := Id.run do
  let some P:=Codec.parse w | return 0
  let records:=P.switches.eraseDups.map fun c=>(c,P.switches.count c)
  let configurations:=2^P.width
  let mut total : ℤ:=0
  for spin in [0:configurations] do
    let mut minus:=spin.testBit P.source.val != spin.testBit P.sink.val
    let mut exponent:=0
    for (c,multiplicity) in records do
      let left:=spin.testBit c.left.src.val != spin.testBit c.left.dst.val
      let right:=spin.testBit c.right.src.val != spin.testBit c.right.dst.val
      if left && right then minus:=minus ^^ (multiplicity%2==1)
      if !left && !right then exponent:=exponent+multiplicity
    let term:ℤ:=3^exponent
    total:=total+(if minus then -term else term)
  return (total / configurations).toNat

private def inspect (label : String) (x : Word) (expected : ℕ) (direct := false) : IO Unit := do
  let files:=queries x
  let readings:=files.map (fun w=>(w,spinReading w))
  for (w,count) in readings do
    unless 0<count do throw (IO.userError s!"{label} produced a zero query")
    if direct then unless count==volume w do throw (IO.userError "spin and tape counts disagree")
  let oracle (w : Word) := ((readings.find? (fun p=>p.1==w)).map Prod.snd).getD 0
  let result:=recover x oracle
  unless result==expected && result==models x do throw (IO.userError s!"{label} recovered {result}")
  unless decision x oracle==(0<expected) do throw (IO.userError s!"{label} decision disagrees")
  IO.println s!"{label} gave model count {result} from {files.length} positive files."

def main : IO Unit := do
  inspect "Empty formula" (BinarySATRaw.code []) 1 true
  inspect "Malformed file" [] 0
  inspect "Empty clause" (BinarySATRaw.code [[]]) 0
  inspect "Positive unit" (BinarySATRaw.code [[([],true)]]) 1
  inspect "Contradictory units" (BinarySATRaw.code [[([],true)],[([],false)]]) 0
  inspect "Tautology with aliased digits" (BinarySATRaw.code [[([],true),([false],false)]]) 2

end TwoTerminalReplicaChecks

def main := TwoTerminalReplicaChecks.main
