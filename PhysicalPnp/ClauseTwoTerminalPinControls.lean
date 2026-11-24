import PhysicalPnp.ClauseTwoTerminalPinCoverage

/-! Opposite satisfiability verdicts at every size have exactly equal
cardinalities on both boundary fragments, even on the standalone bytes. -/
namespace PhysicalPnp.ClauseTwoTerminal.Pins

open Std.Sat
open LocalReferenceSpin (literalCount)
open private unit_pack unit_rows from PhysicalPnp.ClauseTwoTerminalRankTrials

theorem matched (n : ℕ) (sign : Bool) :
    ∃P,Codec.parse (translate (Rank.unitFile n sign))=some P ∧
      P.switches.length=2*n+4 ∧ P.width=3*n+7 ∧
      Nat.card (LocalWords P.switches.length)=3^(2*n+4) ∧
      Nat.card (ParityWords P.switches P.target)=2^(5*n+9) ∧
      ((∃z,Common P z) ↔ sign=true) := by
  let p:=SpectralRawFormula.pack ((Rank.repeated n sign).relabel Fin.val)
  let P:=publish p.formula
  have parsed : SpectralRawFormula.parse (Rank.unitFile n sign)=some p := by
    simp [p,SpectralRawFormula.parse,Rank.unitFile,HistoryCNF.parse_serialize]
  have panel : Codec.parse (translate (Rank.unitFile n sign))=some P := by simp [P,translate,parsed,Codec.roundtrip]
  have names : p.names.length=n+1 := unit_pack n sign
  have rows : p.formula.map List.length=List.replicate (n+2) 1 := by
    rw [show p.formula.map List.length=_ from SpectralRawFormula.clause_shape _]
    simp [Rank.repeated,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,
      List.map_ofFn,List.ofFn_const,List.replicate_succ]
  have clauses : p.formula.length=n+2 := by simpa using congrArg List.length rows
  have contacts : literalCount p.formula=n+2 := by
    simpa [literalCount,List.sum_replicate_nat] using congrArg List.sum rows
  have sizes:=geometry p.formula
  have slots:=congrArg List.length (published_board p.formula)
  simp only [Public.board,List.length_map] at slots
  have count : P.switches.length=2*n+4 := by change (publish p.formula).switches.length=_; omega
  have width : P.width=3*n+7 := by
    change Size (p.names.length+1) p.formula.length _=_
    omega
  have measures:=fragment_sizes p.formula (unit_rows n sign)
  change Nat.card (LocalWords P.switches.length)=3^P.switches.length ∧
    Nat.card (ParityWords P.switches P.target)=2^(4*P.switches.length-P.width) at measures
  have words : Shared (translate (Rank.unitFile n sign)) ↔ ∃z,Common P z := by
    simp [Shared,panel,P,published_proper]
  exact ⟨P,panel,count,width,measures.1.trans (congrArg (3^·) count),
    measures.2.trans (congrArg (2^·) (by omega)),words.symm.trans ((raw _).trans (Rank.unitFile_verdict n sign))⟩

/-- Even an unrestricted rule on the switch count, junction count and both
exact fragment volumes must misclassify one of the two actual source files. -/
theorem counts_insufficient (n : ℕ) (rule : ℕ→ℕ→ℕ→ℕ→Bool) :
    ¬∀(sign : Bool) (P : Public),Codec.parse (translate (Rank.unitFile n sign))=some P →
      (rule P.switches.length P.width (Nat.card (LocalWords P.switches.length))
        (Nat.card (ParityWords P.switches P.target))=true ↔ HistoryCNF.BinarySAT (Rank.unitFile n sign)) := by
  intro both
  obtain ⟨Y,py,my,ry,ly,gy,_⟩:=matched n true
  obtain ⟨N,pn,mn,rn,ln,gn,_⟩:=matched n false
  have yes:=(both true Y py).mpr ((Rank.unitFile_verdict n true).mpr rfl)
  have no:=(both false N pn).trans (Rank.unitFile_verdict n false)
  rw [ly,gy,my,ry] at yes
  rw [ln,gn,mn,rn] at no
  exact Bool.false_ne_true (no.mp yes)

end PhysicalPnp.ClauseTwoTerminal.Pins
