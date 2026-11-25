import PhysicalPnp.IncidenceBagColorSAT
import PhysicalPnp.SpectralRawFormula

/-! The executable graph for a raw binary SAT file uses the dense parser.
Malformed inputs receive the graph of one empty clause, with four vertices
and six edges. The full-demand row of exactly three components tests the
original raw language. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT

open Std.Sat

def impossible : CNF (Fin 0) := [[]]

def raw (x : Word) : Board :=
  match SpectralRawFormula.parse x with
  | none=>compile impossible
  | some p=>compile p.formula

theorem raw_iff (x : Word) : (raw x).Three ↔ HistoryCNF.BinarySAT x := by
  rw [SpectralRawFormula.parse_sat]
  cases got:SpectralRawFormula.parse x with
  | none=>simp [raw,got,compile_iff,impossible,CNF.eval,CNF.Clause.eval]
  | some p=>simp [raw,got,compile_iff]

/-- Every proper coloring covers all demanded boundary clauses, and each
of the three participating components alone has independent-set semantics. -/
theorem three_components (x : Word) :
    (nilBits,fun _=>true)∈(layers (raw x).edges 3).table ↔ HistoryCNF.BinarySAT x :=
  (colorable_iff (raw x).edges 3 (fun _=>true)).trans (raw_iff x)

theorem valid_size (x : Word) (p : SpectralRawFormula.Packed)
    (ok : SpectralRawFormula.parse x=some p) :
    (raw x).sites≤2*x.length+1 ∧ (raw x).edges.length≤3*x.length := by
  obtain ⟨names,size⟩:=SpectralRawFormula.parse_budget x p ok
  obtain ⟨v,e⟩:=sizes p.formula
  simp only [occurrences] at v e
  have read : raw x=compile p.formula:=by simp [raw,ok]
  rw [read]
  constructor
  · rw [v]; omega
  · rw [e]; omega

theorem malformed_size (x : Word) (bad : SpectralRawFormula.parse x=none) :
    (raw x).sites=4 ∧ (raw x).edges.length=6 := by
  rw [raw,bad]
  simpa [impossible,occurrences] using sizes impossible

theorem raw_size (x : Word) :
    (raw x).sites≤2*x.length+4 ∧ (raw x).edges.length≤3*x.length+6 := by
  cases got:SpectralRawFormula.parse x with
  | none=>obtain ⟨v,e⟩:=malformed_size x got; omega
  | some p=>obtain ⟨v,e⟩:=valid_size x p got; omega

end PhysicalPnp.IncidenceBag.Color.SAT
