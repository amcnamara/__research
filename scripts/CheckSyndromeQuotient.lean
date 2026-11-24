import PhysicalPnp.ClauseSyndromeQuotientFork
import PhysicalPnp.ClauseSyndromeQuotientStar
import PhysicalPnp.ClauseSyndromeQuotientTagsWork

/-! Exhaust every two-cell board on two parity readings. Each positive answer
must replay the target on the actual cells. Also check the two-center example
and two raw SAT files passed through the ordinary witness verifier. -/
open PhysicalPnp
open ClauseSyndrome

private def choices : List (Signal 2) := [∅,{0},{1},{0,1}]

private def boards : List (Cell 2) :=
  choices.flatMap fun l=>choices.map fun r=>⟨l,r⟩

private def test (cs : List (Cell r)) (t : Signal r) (wanted : Bool) : IO Unit := do
  let chosen:=Quotient.solve cs t
  unless chosen.isSome == wanted && (chosen.bind (reading cs)) == (if wanted then some t else none) do
    throw (IO.userError "the decision or its physical replay failed")

def main : IO Unit := do
  let mut checks:=0
  for a in boards do
    for b in boards do
      let cs:=[a,b]
      let legal:=outputs cs
      for t in choices do
        test cs t (decide (t∈legal))
        checks:=checks+1
  IO.println s!"{checks} board/target checks with full choice replay"

  let cs:=Quotient.Fork.cells 8
  let t:=Quotient.Fork.target 8
  test cs t true
  let plan:=Quotient.prepare cs t
  unless plan.leaf.1.isEmpty && plan.steps == 10 do
    throw (IO.userError "the two-center board retained a cell")
  let metered:=Quotient.Work.present cs.length cs t
  IO.println s!"Two-center board, {plan.steps} pivots, {metered.inspections} cell inspections, {metered.signals} projected signals"

  let yes:=BinarySATRaw.code [[([],true)]]
  let no:=BinarySATRaw.code [[([],true)],[([],false)]]
  for (w,expected) in [(yes,true),(no,false)] do
    let witness:=Quotient.raw w
    unless witness.isSome==expected &&
        (witness.map (BinarySATVerifier.accepts w)).getD false==expected do
      throw (IO.userError "raw file decision or native verifier failed")
  IO.println "Both raw verdicts checked"

  let original : List (Cell 1):=[⟨{0},∅⟩]
  let tag:=Quotient.Tags.write original {0}
  let (wired,request):=tag.value
  let legal:=reading wired [.left,.left]
  let mismatched:=reading wired [.left,.off]
  unless tag.calls == 5 && (Quotient.locate wired).isNone &&
      legal == some request && mismatched != some request do
    throw (IO.userError "tagged compilation or shared-tag replay failed")
  IO.println "Tagged cell has zero admissible pivots and requires matching actions"
