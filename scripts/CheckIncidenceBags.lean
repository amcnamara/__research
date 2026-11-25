import PhysicalPnp.IncidenceBagGate
import PhysicalPnp.IncidenceBagColorSize
import PhysicalPnp.IncidenceBagExamplesFiles
import PhysicalPnp.IncidenceBagFormulaSetup
import PhysicalPnp.IncidenceBagWorkPrunedClosed
import PhysicalPnp.ClauseFrontierAffineProjection

/-! Cross-check complete words, rejected charts, sparse and wide supplied
orders, a separate affine reader, and graph joins against small brute-force
oracles. The row and work checks are executable algorithm counters. -/
namespace CheckIncidenceBags

open PhysicalPnp IncidenceBag

private def require (p : Bool) (failure : String) : IO Unit :=
  unless p do throw (IO.userError failure)

private def brute (x : Word) : Bool :=
  (SpectralRawFormula.parse x).any fun p =>
    (List.range (2^p.names.length)).any fun bits => p.formula.eval fun i => bits.testBit i.val

private def literals : BinarySATRaw.Formula :=
  [[([],true),([true],false)],[([true],true)]]

private def checkRaw (x : Word) : IO Unit := do
  let expected := brute x
  require (Gate.read x == expected) "single-clause record disagrees with exhaustive search"
  require ((Gate.fromWord x).pruned.card == 1) "one-row interface changed cardinality"
  match Formula.fromWord x with
  | none => require ((HistoryCNF.parse x).isNone && !expected) "chart constructor rejected a valid file"
  | some chart =>
    require (Formula.check x chart == some expected) "constructed chart gives wrong raw verdict"
    let t:=Work.store chart.tree
    let checked:=Formula.Setup.checkedReport x t chart.names.toArray
    require (checked.value == some expected && checked.work > 0) "priced raw chart validation or readout"
    require ((Work.read t).value == expected && (Work.Pruned.read t).value == expected)
      "materialized decision differs from raw formula"
    require (ClauseFrontierAffine.read x == expected) "affine reader disagrees on the same public input"

private def sourceChecks : IO Unit := do
  let cases : List BinarySATRaw.Formula := [[],[[]],[[([],false)]],[[([],true)],[([false],false)]],
    literals,literals.reverse,[[([false,false],true),([],false)],[]]]
  for f in cases do checkRaw (BinarySATRaw.code f)
  for x in [[],[true],[false,true],[true,true,false]] do checkRaw x
  let source := BinarySATRaw.code literals
  let some c := Formula.fromWord source | throw (IO.userError "missing reference chart")
  let reordered := literals.reverse.map fun clause => clause.reverse ++ clause
  require (Formula.check (BinarySATRaw.code (reordered++reordered)) c == some true)
    "equivalent repeated clauses/literals failed validation"
  require (Formula.check (BinarySATRaw.code [[]]) c == none && Formula.check [] c == none)
    "foreign chart or malformed file yielded a decision"
  let aliases := {c with names:=Vector.replicate (Formula.count c.tree) 0}
  require (Formula.check source aliases == none) "chart accepted two private variables with the same name"
  let term:=Work.store c.tree
  require ((Formula.Setup.checkedReport source term #[]).value == none &&
    (Formula.Setup.checkedReport [] term c.names.toArray).value == none &&
    (Formula.Setup.checkedReport source term aliases.names.toArray).value == none)
    "mounted chart validator accepted a malformed file, missing names or aliased private names"

private def census : IO Unit := do
  for k in List.range 6 do
    let p:=Work.store (Examples.permissive k)
    let o:=Work.store (Examples.opposed k)
    require ((Work.report p).value.length == 2^k && (Work.Pruned.report p).value.length == 1)
      "independent optional hits"
    require ((Work.report o).value.length == 2^k && (Work.Pruned.report o).value.length == 2^k)
      "opposite-clause antichain"
  for k in List.range 4 do
    for b in [false,true] do
      for t in [Examples.permissiveClosed k b,Examples.opposedClosed k b] do
        let x:=Examples.word t
        let c : Formula.Chart := ⟨t,Vector.ofFn Fin.val⟩
        require (Formula.check x c == some b && ClauseFrontierAffine.read x == b && brute x == b)
          "matched raw file and independent readers"
      let t:=Work.store (Work.Pruned.closed k b)
      let old:=Work.read t
      let small:=Work.Pruned.read t
      require (old.value == b && small.value == b && old.work ≥ 2^k) "charged closed-table comparison"

private def cycleChecks : IO Unit := do
  for k in [0,1] do
    let n:=Color.Cycle.size k
    let t:=Color.layers (Color.Cycle.edges k) 2
    let stored:=Work.Pruned.report (Work.store t)
    for bits in List.range (2^n) do
      let a : Bits n := fun i => bits.testBit i.val
      let actual:=decide ((nilBits,a)∈t.table)
      require (actual == (Color.Cycle.clause n).eval a) "cycle demand and signed clause"
    require (stored.value.length == n) "odd cycle must retain one maximal mask per possible hole"

def run : IO Unit := do
  sourceChecks
  census
  cycleChecks
  IO.println "Checked source parsing, rejection, repeated names, two independent SAT readers, six growing boundary tables, matched yes/no words, charged reads, and all demands on 3- and 5-cycles."

end CheckIncidenceBags

def main : IO Unit := CheckIncidenceBags.run
