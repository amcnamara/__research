import PhysicalPnp.ClauseQuadraticSolver
import PhysicalPnp.ClauseQuadraticBudget
import PhysicalPnp.SpectralRawFormula

/-! Ordinary binary input for the promised quadratic optimizer. Variable names
are compacted before any interpolation or flow records are generated. -/
namespace PhysicalPnp.ClauseQuadratic

open SpectralRawFormula (Packed parse)

theorem no_cut (F : LocalReferenceSpin.Formula n) (answer : solve F=.unsat)
    (mask : IsingTwoTrackVerifier.State F) : 0≤IsingImprovement.weight F mask := by
  by_contra! neg
  obtain ⟨model⟩ := (IsingImprovement.cuts_iff F).mp ⟨mask,neg⟩
  exact ((unsat_iff F).mp answer).2 ⟨model.val,model.property⟩

def rawDecision (x : Word) : Bool :=
  match parse x with
  | none => false
  | some p => decideSAT p.formula

theorem raw_sound (x : Word) (hit : rawDecision x=true) : HistoryCNF.BinarySAT x := by
  cases h : parse x with
  | none => simp [rawDecision,h] at hit
  | some p =>
    exact (SpectralRawFormula.parse_sat x).mpr ⟨p,h,minimum p.formula,
      (by simpa [rawDecision,h,decideSAT] using hit)⟩

theorem raw_complete (x : Word) (prom : ∀p : Packed,parse x=some p → IsSubmodularQuadratic p.formula) :
    rawDecision x=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct]
  refine ⟨raw_sound x,?_⟩
  intro yes
  obtain ⟨p,h,hit⟩ := (SpectralRawFormula.parse_sat x).mp yes
  simpa [rawDecision,h] using (decide_complete p.formula (prom p h)).mpr hit

/-- At most cubic many undirected unit records in the raw binary word length,
even when the largest name would be exponentially larger than the word. -/
theorem raw_records (x : Word) (p : Packed) (h : parse x=some p) :
    (ClauseQuadraticFlow.records (items p.formula)).length≤(1+x.length*(x.length+1))*(6*x.length) := by
  obtain ⟨names,clauses,_⟩ := SpectralRawFormula.parameter_bounds x p h
  apply (unit_bound p.formula).trans
  gcongr

end PhysicalPnp.ClauseQuadratic
