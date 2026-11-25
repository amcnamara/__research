import PhysicalPnp.FoldedSATEvaluatorVerifier
import PhysicalPnp.FoldedSATMeshFiles
import PhysicalPnp.FoldedSATProbeDecision
import PhysicalPnp.CubeBooleanEquilibriaGrid
import PhysicalPnp.RobustRibbonFiles
import PhysicalPnp.RobustBoundaryRaw
import PhysicalPnp.RobustGridSamplerControl
import PhysicalPnp.RobustWitnessMeshRaw

/-! Executable comparisons of the rational and integer circuits with direct
Boolean evaluation, independent chamber coordinates, and serialized inputs.
The universal continuous perturbation claims are checked by the kernel. -/
namespace CheckRobustGeometry

open PhysicalPnp Std.Sat

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def bits (n mask : ℕ) (i : Fin n) : Bool := mask.testBit i.val

private def location (flags : List Bool) (t : ℚ) : ℚ :=
  flags.foldr (fun b u => if b then 1-u/4 else u/4) t

private def trial (F : RobustWitness.Formula n) : IO Unit := do
  let mut found := false
  for m in List.range (2^n) do
    let s := bits n m
    let yes := F.eval s
    found := found || yes
    for t in ([0,1/2,1] : List ℚ) do
      let x := location (List.ofFn s) t
      let wanted := if yes then 2*t-1 else 3+2*t
      let result := FoldedSAT.Evaluator.report F x
      require (result.value == wanted) "The folded rational signal disagrees with the direct clause value."
      require (result.work == 9+25*n+3*F.length+3*RobustWitness.literals F) "The shared-orbit meter changed."
    let address := FoldedSAT.Evaluator.Certificate.witness s
    let den := FoldedSAT.Evaluator.Certificate.modulus n
    let numerator := (FoldedSAT.Evaluator.Fixed.report F den address.val).value
    require ((address.val : ℚ)/(den : ℚ) == location (List.ofFn s) (1/2)) "The encoded midpoint moved."
    require (address.val%2 == 1 && address.val.size ≤ 2*n+1) "The midpoint dyadic precision changed."
    require ((numerator == 0) == yes) "Integer zero and Boolean witness disagree."
    let center : Fin (n+1) → ℚ := Fin.lastCases (1/2) (fun i => if s i then 3/4 else 1/4)
    let vector := (CubeBooleanEquilibria.report F center).value
    require ((vector.toArray.all (· == 0)) == yes) "The square-field equilibrium disagrees with SAT."
  let w := HistoryCNF.serialize F
  let board := RobustWitness.load w
  let mesh := (RobustWitness.Mesh.raw w).value
  require (mesh.2.samples.length == 2*2^board.names+1) "The explicit table lost an endpoint."
  let anyZero := (List.finRange (FoldedSAT.Evaluator.Certificate.modulus board.names)).any
    (FoldedSAT.Evaluator.Certificate.check board.source)
  require (anyZero == found) "An unexpected zero appeared between encoded Boolean centers."

private def files : IO Unit := do
  for a in List.range 4 do
    for b in List.range 4 do
      let w := RobustRibbon.Files.joined (bits 2 a) (bits 2 b)
      require ((IncidenceBag.Color.SAT.Menu.Index.reader w) == (a == b)) "Raw equality reader changed."
  let q : RobustWitness.Formula 1 := [[(0,true)]]
  let bad : RobustWitness.Formula 1 := [[(0,true)],[(0,false)]]
  let yes := RobustGridSampler.find (CubeBooleanEquilibria.oracle (m:=20) q)
  let no := RobustGridSampler.find (CubeBooleanEquilibria.oracle (m:=20) bad)
  require (yes.isSome && no.isNone) "Rational grid search failed to separate a root and a unit gap."
  require ((RobustGridSampler.find RobustGridSampler.Control.exactGrid).isSome)
    "The removable midpoint zero should be seen by a residual-only reader."
  for (n,expected) in ([(0,1),(1,9),(2,21),(3,37),(4,53),(5,73)] : List (ℕ × ℕ)) do
    let w := FoldedSAT.MeshFiles.file n
    let p := RobustWitness.load w
    require (w.length == expected && p.names == n) "Raw tautology spelling or dense name count changed."
    for m in List.range (2^p.names) do
      let addr := (FoldedSAT.Evaluator.Certificate.witness (bits p.names m)).val
      let result := FoldedSAT.Evaluator.Certificate.verifier w addr
      require result.value "The raw integer verifier missed a tautology model."
    let extra := FoldedSAT.Evaluator.Certificate.modulus p.names
    require (!(FoldedSAT.Evaluator.Certificate.verifier w extra).value) "Out-of-range address was accepted."
  for k in [0,1,2,4,8] do
    for verdict in [false,true] do
      let w := QuantumRawParity.word (RobustBoundary.Raw.input k verdict)
      let ((mesh,answer),cost) := RobustBoundary.Raw.prepare w
      require (answer == verdict && cost ≤ 27*w.length+49) "The raw signed fan reader or its meter changed."
      require (mesh.length == 24*(4*(k+1)+2)) "The fan emitted an unexpected prism record count."
  for w in ([[],[true]] : List Word) do
    let board := RobustWitness.load w
    require (!((List.finRange (FoldedSAT.Evaluator.Certificate.modulus board.names)).any
      (FoldedSAT.Evaluator.Certificate.check board.source))) "A malformed file produced a false certificate."

private def probes : IO Unit := do
  let patterns := (List.range 8).map (bits 3)
  for i in List.range 129 do
    let q := (i : ℚ)/128
    let background := FoldedSAT.Probe.base 3 q
    let mut changed := 0
    for s in patterns do
      let yes := FoldedSAT.ProbeFiles.formula s true
      let no := FoldedSAT.ProbeFiles.formula s false
      require (FoldedSAT.Probe.signal no q == background) "A contradictory file leaked a sign into the background."
      if FoldedSAT.Probe.signal yes q != background then changed := changed+1
    require (changed ≤ 1) "An exact rational probe distinguished multiple hidden assignments."
  for s in patterns do
    let center := location (List.ofFn s) (1/2)
    let detected := patterns.filter (fun t => FoldedSAT.Probe.signal (FoldedSAT.ProbeFiles.formula t true) center < 2)
    require (detected == [s]) "A center probe failed to identify exactly its own assignment."
    for b in [false,true] do
      let w := FoldedSAT.ProbeFiles.word s b
      require (FoldedSAT.ProbeFiles.read w == b && w.length == FoldedSAT.ProbeFiles.width 2)
        "The equal-length raw probe files disagreed with their one-pass reader."

def run : IO Unit := do
  trial ([] : RobustWitness.Formula 0)
  trial ([[]] : RobustWitness.Formula 0)
  for n in [1,2,3] do
    let ids := List.finRange n
    trial (RobustWitness.guards n)
    for m in List.range (2^n) do
      let units : RobustWitness.Formula n := ids.map (fun i => [(i,bits n m i)])
      trial units
      trial (units ++ ids.map (fun i => [(i,!(bits n m i))]))
  files
  probes
  IO.println "Boolean models, folded dyadic centers, rational fields, grid promises, original equality files, and exact clipped probes agree."

end CheckRobustGeometry

def main : IO Unit := CheckRobustGeometry.run
