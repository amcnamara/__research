import PhysicalPnp.ClauseTriangleRepair

/-! One meter from the first raw bit to a checked vector at the original
numeric names. Triangle extraction, equality merging and all table passes
operate on materialized public inputs. -/

namespace PhysicalPnp.ClauseTriangleRepair

open ClauseEnergyPolynomial (Meter)
open SpectralRawSearch (Result)
open SpectralRawFormula (Packed)
open ClauseImplicationTriangles (linked)

def loadReport (p : Packed) : Meter (Option Result) :=
  let ties := ClauseImplicationTriangles.linkedReport p.formula
  let contraction := ClauseEqualityQuotient.prepare ties.value p.formula
  let work := ClauseRenamedRepair.run p.formula contraction.value.1 contraction.value.2
  ⟨work.value.map (fun v=>⟨p,v.get⟩),ties.work+contraction.work+work.work+2⟩

theorem load_value (p : Packed) : (loadReport p).value=load p := by
  simp only [loadReport,ClauseImplicationTriangles.linkedReport_value,ClauseEqualityQuotient.prepare_value]
  rfl

def report (w : Word) : Meter (Option Result) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let result := loadReport p
    ⟨result.value,parsed.work+result.work+1⟩

theorem report_value (w : Word) : (report w).value=search w := by
  cases h : SpectralRawFormula.parse w <;> simp [report,search,ClauseLocalBlocks.parsePacked_value,h,load_value]

def overhead (L : ℕ) := 20*(L+1)^3+15*(L+1)^2+ClauseRenamedRepair.workBound L+2

theorem loaded_work (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p) :
    (loadReport p).work≤overhead w.length := by
  obtain ⟨n,cs,records⟩ := SpectralRawFormula.parameter_bounds w p parsed
  have ties := ClauseImplicationTriangles.linkedReport_work p.formula
  have cubic : 20*(p.formula.length+1)^3≤20*(w.length+1)^3 := by gcongr
  have links : (linked p.formula).length≤p.formula.length :=
    (List.length_filter_le ..).trans (List.length_filterMap_le ..)
  have prep := ClauseEqualityQuotient.packed_work w p parsed _ links
  let es := linked p.formula
  let Q := ClauseEqualityQuotient.quotient es p.formula
  have qs : Q.length≤w.length := (ClauseEqualityQuotient.clause_count ..).le.trans cs
  have bound := (SpectralRawFormula.parse_budget w p parsed).2
  have entries : ClauseLocalBlocks.literals Q≤w.length := by
    change ((ClauseEqualityQuotient.quotient es p.formula).map List.length).sum≤_
    rw [ClauseEqualityQuotient.shape]
    omega
  have rest := ClauseRenamedRepair.run_work p.formula (ClauseEqualityQuotient.compile es) Q w.length n qs entries records
  simp only [loadReport,ClauseImplicationTriangles.linkedReport_value,ClauseEqualityQuotient.prepare_value,overhead]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (ties.trans cubic) prep) rest) 2

theorem work (w : Word) : (report w).work≤35*(w.length+1)^3+overhead w.length+1 := by
  have parse := ClauseLocalBlocks.parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none => simp only [report,ClauseLocalBlocks.parsePacked_value,h]; omega
  | some p =>
    have cost := loaded_work w p h
    simp only [report,ClauseLocalBlocks.parsePacked_value,h]; omega

theorem polynomial (w : Word) : (report w).work≤100000*(w.length+1)^4 := by
  apply (work w).trans
  unfold overhead ClauseRenamedRepair.workBound ClauseLocalAffineWork.solverBound
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

end PhysicalPnp.ClauseTriangleRepair
