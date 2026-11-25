import PhysicalPnp.IncidenceBagColorSATBits
import PhysicalPnp.IncidenceBagColorFileReadGuardWork
import PhysicalPnp.IncidenceBagColorFileReadNative
import PhysicalPnp.IncidenceBagColorNeutralChain
import PhysicalPnp.IncidenceBagColorNeutralEnergyRaw
import PhysicalPnp.IncidenceBagColorNeutralFibers
import PhysicalPnp.IncidenceBagColorPoolExactTips
import PhysicalPnp.IncidenceBagColorSATMenuChannel
import PhysicalPnp.IncidenceBagColorSATMenuIndex
import PhysicalPnp.IncidenceBagColorLists
import PhysicalPnp.IncidenceBagColorStream
import PhysicalPnp.IncidenceBagColorTwoThirdWheel
import PhysicalPnp.IncidenceBagFormulaPrunedStorage

/-! Compare polynomial two-color recognition, twin-ring streaming, and the
SAT graph construction with independent small exhaustive tests. -/
namespace CheckBoundaryColors

open PhysicalPnp IncidenceBag Color

private def require (p : Bool) (why : String) : IO Unit := unless p do throw (IO.userError why)

private def colorSearch (edges : List (ℕ × ℕ)) (q : ℕ) : ℕ → Array ℕ → Bool
  | fuel,assigned =>
    if edges.any (fun (a,b) => a<assigned.size && b<assigned.size && assigned[a]! == assigned[b]!)
    then false else match fuel with
    | 0 => true
    | t+1 => (List.range q).any fun j => colorSearch edges q t (assigned.push j)

private def threeCases : IO Unit := do
  let cases : List (Word × Bool) := [([],false),([true],false),([false],true)] ++
    ([([[]],false),([[([],true)]],true),([[([],true)],[([],false)]],false),
       ([[([],true),([],false),([],true)]],true),([[([],true),([true],false),([],false),([true],true)]],true)] :
       List (BinarySATRaw.Formula × Bool)).map fun (f,b) => (BinarySATRaw.code f,b)
  for (x,expected) in cases do
    let graph:=SAT.raw x
    let edges:=graph.edges.map fun (i,j) => (i.val,j.val)
    require (colorSearch edges 3 graph.sites #[] == expected) "three-color raw SAT encoding"
    require (graph.sites ≤ 2*x.length+4 && edges.length ≤ 3*x.length+6) "raw graph size"
    let emitted:=SAT.Emit.spell x
    require (SAT.Emit.readWord emitted.value == (graph.sites,edges) && emitted.work ≤ 2000*(x.length+1)^3)
      "raw graph bit stream"

private def twoCases : IO Unit := do
  let triangle : Edges 3 := [(0,1),(1,2),(2,0)]
  for g in [triangle, [(0,0)], [(0,1),(0,1)], []] do
    for bits in List.range 8 do
      let d := Vector.ofFn (fun i : Fin 3 => bits.testBit i.val)
      let live:=g.filter (fun (i,j) => d.get i && d.get j)
      let expected:=colorSearch (live.map (fun (i,j) => (i.val,j.val))) 2 3 #[]
      let result:=Two.report g d
      require (result.value.isSome == expected && result.work ≤ Two.budget 3 g.length) "two-color reader"

private def twins : IO Unit := do
  let k:=0
  let n:=Cycle.size k
  let ring:=Twins.graph k
  let hardware:=ShellGrowthControl.line (0 : Fin 1)
  for mask in List.range (2^(n*2)) do
    let f : Bits (n*2):=fun i => mask.testBit i.val
    let expected:=Twins.scan f
    let colors:=Two.report ring (Vector.ofFn f)
    require (colors.value.isSome==expected && (Twins.detector hardware).output f (n*2)==expected)
      "two-region demand on the twin triangle"
    let selection:=fun (j : Fin n) => mask.testBit j.val
    require (!Twins.scan (Twins.selected selection)) "one demanded twin per position"
    let x:=file ring 2 f
    require ((FileRead.demand x).value == some (List.ofFn f) && FileRead.Native.raw x == expected)
      "one-pass physical file reader and reconstruction of its demands"
    let guard:=FileRead.Guard.read x
    let solver:=FileRead.Guard.solve x
    require (guard.value == some expected && solver.value == expected && solver.work == guard.work+1)
      "validated shortcut on a canonical file"
    if mask==0 || mask==63 then
      let machine:=FileRead.Native.machine
      let start:=machine.initial x []
      let before:=(machine.run start x.length).control
      require ((match before with | .live _ => true | .halt _ => false) &&
        (machine.run start (x.length+1)).control == .halt expected) "actual one-head file machine"

private def dispatch : IO Unit := do
  let fakeYes : BinarySATRaw.Formula := List.replicate 6 [([],true),([],true)]
  let fakeNo : BinarySATRaw.Formula := List.replicate 6 [([],true),([],true),([],false),([],true)] ++ [[]]
  for (F,b) in [(fakeYes,true),(fakeNo,false)] do
    let x:=BinarySATRaw.code F
    require ((FileRead.read x).value == some (!b) && (FileRead.Guard.read x).value == none &&
      (FileRead.Guard.solve x).value == b) "unguarded opposite verdict or fallback"
  for (x,b) in [([],false),([false],true),(BinarySATRaw.code [[]],false)] do
    require ((PoolRead.run x (PoolRead.every x)).value==b) "fully nominated input-dependent graph"
  let duplicated : Work.Job (List ℕ):=⟨[0,0,10000],4⟩
  require ((PoolRead.run [false] duplicated).value && !(PoolRead.run [false] ⟨[],1⟩).value)
    "duplicate and out-of-range suggestions on the palette triangle"

private def originalMenu : IO Unit := do
  for i in List.range 4 do
    let s : Bits 2:=fun j => i.testBit j.val
    let x:=SAT.Menu.file s
    let g:=SAT.raw x
    require (x.length==33 && g.sites==29 && g.edges.length==57) "equal-size forced-sign raw files"
    require (SAT.Menu.readsSet g (SAT.Menu.publicSet x)) "input-dependent full third class"
    for j in List.range 4 do
      let t : Bits 2:=fun z => j.testBit z.val
      require (SAT.Menu.readsSet g (SAT.Menu.installed t) == (i==j)) "raw forced-sign incidence matrix"
  for k in [0,1,2,3] do
    require ((SAT.Menu.fullMenu k).card == 2^k) "distinct installed layouts"

private def candidates : IO Unit := do
  for k in [0,1,2] do
    for b in [false,true] do
      let fit:=Third.search (Third.Wheel.wheel k b) (Third.Wheel.all k) {0}
      require (fit.value.isSome == b) "single nominated hub on the odd wheel"
  for bits in List.range 8 do
    let s : Bits 3 := fun i => bits.testBit i.val
    let g:=Lists.tripartite (Lists.hidden s)
    let proposed:=Lists.readSide g (Lists.vertex 0 0)
    require ((Third.check g Finset.univ proposed).value.isSome) "graph-dependent third class"
    for other in List.range 8 do
      let alt : Bits 3:=fun i => other.testBit i.val
      for col in List.finRange 3 do
        let possible:=(Third.check g Finset.univ (Lists.side (Lists.hidden alt) col)).value.isSome
        require (possible == (other == bits)) "a fixed third-class proposal crossed boards"

/-- Enumerate the two possible carries and all nine pairs of helper
colors at each physical cell. This reads the five graph bonds directly. -/
private def routed (row : List (Bool × Bool)) : Bool :=
  let final:=row.foldl (fun (alive : List ℕ) (value,pick) =>
    [0,1].filter fun out => alive.any fun prev => (List.range 3).any fun u => (List.range 3).any fun v =>
      (u==2)==pick && prev != u && value.toNat != v && u != v && u != out && v != out) [0]
  final.contains 1

private def multiplicities : IO Unit := do
  for n in List.range 6 do
    for v in List.range (2^n) do
      let inputs : Bits n:=fun i => v.testBit i.val
      let allowed:=(List.range (2^n)).countP fun mask =>
        routed (List.ofFn (fun i : Fin n => (inputs i,mask.testBit i.val)))
      require (allowed == SAT.Neutral.count inputs && allowed==v) "enumerated neutral helper masks"
  for w in List.range 9 do
    let a : Bits 1:=fun _ => true
    require (SAT.Neutral.count (SAT.Neutral.truthRow (SAT.Neutral.Order.front w) a)==1 &&
      SAT.Neutral.count (SAT.Neutral.truthRow (SAT.Neutral.Order.back w) a)==2^w)
      "the order of a forced clause changed the number of layouts"

private def physicalStates : IO Unit := do
  for w in [0,1] do
    let a : Bits 1:=fun _ => true
    let early:=SAT.Neutral.Order.front w
    let late:=SAT.Neutral.Order.back w
    require (Fintype.card (SAT.Neutral.Fibers.Micro early a)==1 &&
      Fintype.card (SAT.Neutral.Fibers.Micro late a)==2^w) "actual bond-satisfying microstates"
    for c in [early,late] do
      let energeticallyGood:=(Finset.univ.filter (fun h : SAT.Local c.length → SAT.Palette =>
        SAT.Neutral.Energy.row c a h==0)).card
      require (energeticallyGood==1) "local energy correction"
  for m in List.range 7 do
    let ops:=SAT.Neutral.Barrier.route m
    let initial:=SAT.Neutral.Barrier.base m false
    let chain:=SAT.Neutral.Chain.route m
    let start:=SAT.Neutral.Chain.ground m false
    require (chain.length==9*m && SAT.Neutral.Chain.peak start chain≤3 &&
      decide (SAT.Neutral.Chain.finish start chain=SAT.Neutral.Chain.ground m true))
      "finite-degree single-site energy route"
    require (ops.length==8*m+1 && SAT.Neutral.Barrier.peak initial ops==(if m==0 then 0 else m+1) &&
      decide (SAT.Neutral.Barrier.finish initial ops=SAT.Neutral.Barrier.base m true)) "single-site energy barrier"
  for (x,yes) in [([],false),([false],true),(BinarySATRaw.code [[]],false),
      (BinarySATRaw.code [[([],true)],[([],false)]],false)] do
    require (SAT.Neutral.Energy.zeroDecision x==yes) "finite-state energy search on original file"

private def channels : IO Unit := do
  for t in List.range 4 do
    let plan:=SAT.Menu.Channel.prefixPlan 1 1 1 t
    let wins:=(List.range 8).countP fun i =>
      SAT.Menu.Channel.succeeds plan (fun j : Fin 3=>i.testBit j.val)
    require (wins==4*min t 2) "physical retained-record and transmitted-bit channel"
  for k in List.range 4 do
    for word in List.range (2^k) do
      let s : Bits k:=fun j=>word.testBit j.val
      let x:=SAT.Menu.file s
      let board:=SAT.raw x
      let tips:=SAT.Menu.Mass.publicTips x
      let colors:=List.ofFn (SAT.fromModel (SAT.Menu.source s) s)
      require (((List.finRange 3).map colors.count)==[6*k+1,4*k+1,3*k+1] &&
        (PoolRead.clip board.sites tips).card==3*k+1) "exact class population"
      for i in List.finRange k do
        for b in [true,false] do
          let full:=SAT.Menu.Index.word s i b
          require (full==SAT.Menu.Index.stored s ++ SAT.Menu.Index.request i b &&
            SAT.Menu.Index.reader full == (s i==b)) "same physical prefix with a late yes/no request"
      let supplied:=PoolExact.Tips.propose x
      require (supplied.value==tips && supplied.work ≤ PoolExact.Tips.setup x.length)
        "raw proposal generation and charge"
      let w:=SAT.Menu.Native.mask x
      let writer:=SAT.Menu.Native.machine
      let z:=writer.run (writer.initial x []) (2*x.length+3)
      let tape:=SAT.Menu.Native.display ∘ z.tape
      require (BinarySATVerifier.accepts x w && w.count true==2*k && z.control == .halt true && z.pos==0 &&
        (List.range x.length).all (fun i=>tape i == .bit (w[i]?.getD false)) &&
        tape (-1) == .blank && tape x.length == .delimiter) "physical signed-file witness tape"
      if k≤1 then
        require ((PoolRead.run x ⟨tips,0⟩).value && !(PoolRead.run x ⟨tips.drop 1,0⟩).value)
          "minimum pool versus dropping one site"

private def rowCopy : IO Unit := do
  let row:=Work.pack (nilBits,nilBits)
  for xs in [[],[row],[row,row]] do
    let bits:=Formula.Setup.rowStream xs
    require (bits.length == xs.length+1) "zero-width rows need lengths"
    require (Formula.Setup.readRowStream 0 0 (bits++[true]) == some (xs,[true]))
      "retained table decoder lost its tail"

def run : IO Unit := do
  threeCases
  twoCases
  twins
  candidates
  dispatch
  originalMenu
  multiplicities
  channels
  physicalStates
  rowCopy
  IO.println "Checked eight encoded SAT graphs, 32 loop/triangle/duplicate-edge demands, 64 twin-triangle streams and guarded raw files, two actual one-head executions, false-positive and false-negative controls, six wheel decisions, 192 tripartite and 16 original-file cross-checks, pool clipping, 1,365 independent helper-mask checks, nine occurrence-order comparisons, actual bond and corrected energies, four communication budgets, 15 color histograms and physical witness tapes, paired high-fanout and chain energies, 68 late SAT queries, and zero-width table delimiters."

end CheckBoundaryColors

def main : IO Unit := CheckBoundaryColors.run
