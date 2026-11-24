import PhysicalPnp.PaddedOracleNative
import PhysicalPnp.OraclePhysicalSeparation
import PhysicalPnp.OracleDirectoryBuilder
import PhysicalPnp.OracleEffectiveChecks
import PhysicalPnp.OracleEffectiveCost
import PhysicalPnp.OracleCantorSampler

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

private def catalogMemory : IO Unit := do
  let table := PaddedOracle.effective 1 [[true]]
  let yes := PaddedOracle.requestAt 2 0 []
  let no := PaddedOracle.requestAt 2 1 []
  check (!table [] && table [true] && !table [false]) "The effective memory lost its finite prefix"
  check (yes.length==81 && no.length==257 && table yes && !table no)
    "The first two machines in the complete effective catalog should have opposite answers"
  IO.println s!"The full catalog program preserved its one-bit prefix and computed opposite answers at address lengths {yes.length} and {no.length}."

private def sparseProgram : IO Unit := do
  let negative := OracleEffective.effective 0 []
  for (n,expected) in [(0,[]),(1,[]),(2,[]),(3,[[false,false,false]]),(4,[[false,false,false,false]])] do
    check (((OracleDirectory.addresses n).filter negative)==expected) "The sparse program disagrees with the short slices"
  let marks : List Word := [[false,true],[true,false]]
  let extended := OracleEffective.effective 2 marks
  check (((OracleDirectory.addresses 2).filter extended)==marks &&
    ((OracleDirectory.addresses 3).filter extended).isEmpty && ((OracleDirectory.addresses 4).filter extended).isEmpty)
    "The sparse program failed to preserve both observed marks"
  IO.println "The separating program left lengths zero through two empty, marked only 000 and 0000 at the next lengths, and preserved two observed marks in a separate run."

private def clockSums : IO Unit := do
  let marks : List Word := [[true,false]]
  let mut tested := 0
  let mut peak := 0
  for n in List.range 7 do
    for w in OracleDirectory.addresses n do
      let (bit,ticks) := OracleEffective.measuredBit 2 marks w
      check (bit==OracleEffective.effective 2 marks w && ticks + 2^(min 2 n+1) ≤ 2^(n+1))
        "Bounded stage selection changed an address or exceeded its clock sum"
      peak := max peak ticks
      tested := tested+1
  IO.println s!"The bounded evaluator agreed on {tested} addresses through six bits. Its largest sum of selected clock deadlines was {peak}."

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

private def precision : IO Unit := do
  let marks : List Word := [[],[true],[false,false,false]]
  let signal : ℚ := (marks.map (fun w => 2 / (3:ℚ)^(OracleCantorCode.rank w+1))).sum
  check (signal==4862/6561) "Unexpected exact finite-mark probability"
  for i in List.range 24 do
    check (OracleCantorCode.decodeDigit i signal==marks.contains (OracleCantorCode.unrank i))
      "A decoded ternary digit differs from the original address"
  let stopped := OracleCantorCode.Fair.hits Option.isNone 5 0
  let samples := (OracleCantorCode.Fair.records 5).length
  let hits := OracleCantorCode.Fair.hits (OracleCantorCode.Fair.yes marks.contains) 5 0
  check (stopped==32 && samples==1024 && (hits:ℚ)/samples ≤ signal && signal ≤ (hits+stopped:ℚ)/samples)
    "The enumerated fair-coin transcripts missed the exact probability interval"
  IO.println s!"The probability {signal} returned the first 24 memory bits under exact digit decoding. Of {samples} five-pair fair-coin transcripts, {hits} saw a mark and {stopped} timed out."

def main : IO Unit := do
  recursiveRead
  verifyWord
  catalogMemory
  sparseProgram
  clockSums
  directory
  precision
