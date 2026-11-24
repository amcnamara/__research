import PhysicalPnp.PaddedOracleCollapse
import PhysicalPnp.OraclePhysicalSeparation
import PhysicalPnp.OracleDirectoryBuilder

open PhysicalPnp

private def check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

private def limits (i _ : ℕ) : ℕ := if i=0 then 0 else 1
private def request (i : ℕ) (x : Word) := PaddedOracle.requestAt (limits i x.length) i x

private def nested (enabled : Bool) : PaddedOracle.Verifiers := fun i _ w =>
  if i=0 then .leaf (enabled && w==[true])
  else .ask (request 0 []) (fun b => .leaf (!b))

private def recursiveRead : IO Unit := do
  let inner := request 0 []
  let outer := request 1 []
  check (inner.length==1 && outer.length==82) "Unexpected lengths of the two prepared oracle addresses"
  for b in [false,true] do
    let O := PaddedOracle.assembleMemory (nested b) limits (fun _ _ => 1) (fun _ => true)
    check (O inner==b && O outer==(!b) && O [true]==true)
      "The short query, nested query or background cell disagrees"
    IO.println s!"One fixed memory returned {O inner} at its one-bit address and {O outer} at its 82-bit verifier address."

private def verifyWord : IO Unit := do
  let word : Word := [true,false,true]
  let a : OraclePhysical.Oracle := fun w => w==word
  let run (x w : Word) := OraclePhysical.Native.tree OraclePhysical.Native.witnessMachine (x.length+1) x w
  let x := OraclePhysical.unary 3
  check ((run x word).trace a==[(word,true)] && (run x word).run a)
    "The native verifier missed its exact marked address"
  let other : Word := [false,false,false]
  check ((run x other).trace a==[(other,false)] && !(run x other).run a &&
    (run [false,true,false] word).cost a==0 && (run x [true]).cost a==0)
    "The reject path or address length check disagrees"
  IO.println "The same finite verifier checked a marked and unmarked three-bit witness with one address read each. It rejected a nonunary input and a short witness before querying."

private def directory : IO Unit := do
  let marks : List Word := [[],[false,false],[true,false,true]]
  let base : Word → Bool := fun w => marks.contains w
  let builder := OracleDirectory.construct 3
  let data := builder.data base
  let expected := [true,false,false,true,false,false,true,true,false,true]
  check (data==expected && data==OracleDirectory.file base 3) "Unexpected serialized sparse directory"
  for n in List.range 4 do
    for w in OracleDirectory.addresses n do
      check (OracleDirectory.membership data w==base w) "Directory membership differs from the source"
  let offsets := (List.range 4).map OracleDirectory.offset
  let reads := (builder.visits OracleDirectory.empty).length
  check (offsets==[0,1,3,6] && reads==15) "Unexpected flag offsets or preparation cost"
  IO.println s!"Four slices used {data.length} bits with flags at {offsets}. Preparing them on empty memory took {reads} addressed reads."

def main : IO Unit := do
  recursiveRead
  verifyWord
  directory
