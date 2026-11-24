import PhysicalPnp.ClauseFrontierSearch
import PhysicalPnp.ClauseFrontierAffineSearch
import PhysicalPnp.ClauseFrontierSemanticWitness

/-! Exhaustive small public CNF files and independent Boolean truth tables.
The writer cross-check executes the finite single-head transition table. -/
namespace CheckClauseFrontiers

open PhysicalPnp Std.Sat
open private driver Mode from PhysicalPnp.ClauseFrontierSemanticNative

private def check (result : Bool) (msg : String) : IO Unit :=
  unless result do throw (IO.userError msg)

private def wordsOf (alphabet : List α) : ℕ→List (List α)
  | 0=>[[]]
  | n+1=>alphabet.flatMap fun c=>(wordsOf alphabet n).map (c::·)

private def through (alphabet : List α) (n : ℕ) :=
  (List.range (n+1)).flatMap (wordsOf alphabet)

private def truth (F : CNF (Fin n)) (bits : ℕ) :=
  F.all fun c=>c.any fun l=>bits.testBit l.1.val == l.2

private def actual (F : CNF (Fin n)) := (List.range (2^n)).any (truth F)

private def wordTruth (w : Word) :=
  (SpectralRawFormula.parse w).any fun p=>actual p.formula

private def caps : List (Option ℕ) := [none,some 0,some 2,some 5,some 12]

private def small : IO Unit := do
  let lits : List (Fin 2×Bool) := [(0,false),(0,true),(1,false),(1,true)]
  let clauses := through lits 2
  let formulas : List (CNF (Fin 2)) := through clauses 3
  let mut yesCount := 0
  let mut affineTests := 0
  for F in formulas do
    let yes := actual F
    if yes then yesCount := yesCount+1
    for cap in caps do
      match ClauseFrontier.solve cap F with
      | some model=>check (yes && F.eval model) "Frontier returned a spurious assignment"
      | none=>check (!yes) "Frontier missed a satisfiable formula"
    let readout := ClauseFrontierAffine.run F
    check (readout.result.isSome == yes) "Affine readout disagrees with truth table"
    if let some model:=readout.result then
      check (F.eval model.get) "Affine readout returned a false assignment"
    affineTests := affineTests+readout.tested
  IO.println s!"{formulas.length} ordered CNFs on two variables, 0–3 rows, width 0–2. {yesCount} SAT. {caps.length*formulas.length} frontier decisions, {formulas.length} affine decisions, {affineTests} affine candidate tests."

private def rawCases : IO Unit := do
  let aliases:=BinarySATRaw.code [[([],true),([false,false],false)],[([true],false)]]
  let contradiction:=BinarySATRaw.code [[([],true)],[([false,false],false)]]
  let inputs:=through [false,true] 9++[aliases,contradiction]
  let mut parsed := 0
  let mut yesCount := 0
  for w in inputs do
    let yes:=wordTruth w
    if (SpectralRawFormula.parse w).isSome then parsed:=parsed+1
    if yes then yesCount:=yesCount+1
    check (ClauseFrontierAffine.raw w==yes) "Raw affine decision mismatch"
    for cap in caps do
      let mask:=ClauseFrontier.recover cap w
      check (mask.isSome==yes) "Raw frontier decision mismatch"
      if let some m:=mask then check (BinarySATVerifier.accepts w m) "Raw occurrence mask failed verification"
  check (wordTruth [false] && !wordTruth (BinarySATRaw.code [[]]) && !wordTruth [] &&
    wordTruth aliases && !wordTruth contradiction) "A fixed empty/malformed/alias control disagreed"
  IO.println s!"{inputs.length} raw files (all through nine bits and two alias controls). {parsed} parsed, {yesCount} SAT, {caps.length*yesCount} returned masks accepted by the original verifier."

private def factored : IO Unit := do
  let F : CNF (Fin 3) := [[(2,true)],[(0,true),(1,true)],[(0,false),(1,false)]]
  let A:=ClausePairBlindRestriction.restrict F 0 false
  let B:=ClausePairBlindRestriction.restrict F 0 true
  let cmp:=List.range 8
  check (cmp.any (fun x=>truth A x && !truth B x) && cmp.any (fun x=>truth B x && !truth A x))
    "The two claimed incomparable residuals are comparable"
  check (!(ClauseFrontier.coversRows A B) && !(ClauseFrontier.coversRows B A)) "Unexpected row subsumption"
  check ((ClauseFrontier.merge? 1 A B).isNone) "The one-record cap should refuse this merge"
  let some C:=ClauseFrontier.merge? 2 A B | throw (IO.userError "The two-record merge failed")
  check (cmp.all (fun x=>truth C x == (truth A x || truth B x))) "Factored join changes a truth-table entry"
  check (LocalCNF.records C < LocalCNF.records A && LocalCNF.records C < LocalCNF.records B)
    "The joined table did not shrink below each child"
  for (L,R) in [(A,B),(B,A),(C,A),(A,C),(C,C)] do
    let probe:=ClauseFrontierSemantic.differenceFile L R
    let differs:=cmp.any fun x=>truth L x && !truth R x
    check ((SpectralRawFormula.parse probe).isSome && wordTruth probe==differs)
      "Compiled non-inclusion witness disagreed with the child truth tables"
  IO.println s!"Incomparable children use {LocalCNF.records A} and {LocalCNF.records B} records. The exact join uses {LocalCNF.records C}. All {cmp.length} completions and five raw non-inclusion tests checked."

/-- The typed finite tape table used by the certified numerical writer. Return
when its head comes home and inspect all output marks, including the delimiter. -/
private def tapeCase (w : Word) : IO ℕ := do
  let code:=HistoryWriter.Stream.Tape.table driver (some (Mode.check .top))
  let expected:=ClauseFrontierSemantic.reduce w
  let mut current:=code.initial w
  for t in [:ClauseFrontierSemantic.Native.ticks w.length+1] do
    match current.ctrl with
    | .inl _=>current:=code.step current
    | .inr verdict=>
      check (verdict && current.pos==0) "Single-head writer halted at an incorrect endpoint"
      for (b,i) in expected.zipIdx do
        check ((current.tape (i:ℤ)).out == .bit b) "Single-head writer emitted an incorrect bit"
      check ((current.tape (expected.length:ℤ)).out == .delimiter) "Writer missed final delimiter"
      check ((current.tape ((expected.length+1:ℕ):ℤ)).out == .blank) "Unexpected trailing output mark"
      let some p:=SpectralRawFormula.parse expected | throw (IO.userError "Writer emitted malformed CNF")
      if ok : 0<p.names.length then
        let i : Fin p.names.length:=⟨0,ok⟩
        let child (b : Bool) (z : ℕ) := p.formula.eval (Function.update (fun j=>z.testBit j.val) i b)
        let separate:=(List.range (2^p.names.length)).any fun z=>child false z != child true z
        check (separate == wordTruth w) "First-child equality failed to reflect source UNSAT"
        check (p.names.get i==2 && child false (2^p.names.length-1) && child true (2^p.names.length-1))
          "The two packed branches lost their known common completion"
        return t
      throw (IO.userError "Writer omitted its selector")
  throw (IO.userError "Single-head writer exceeded its formal clock")

def run : IO Unit := do
  small
  rawCases
  factored
  let cases : List Word := [[],[false],[true],BinarySATRaw.code [[]],
    BinarySATRaw.code [[([],true)]],BinarySATRaw.code [[([],true)],[([false],false)]]]
  let mut timings : List ℕ:=[]
  for w in cases do timings:=(←tapeCase w)::timings
  IO.println s!"{cases.length} compiled single-head writes matched the emitted bits, terminal marks and exact sibling truth tables. Head steps {timings.reverse}."

end CheckClauseFrontiers

def main : IO Unit := CheckClauseFrontiers.run
