import PhysicalPnp.ClausePairBlindRestrictionCover
import PhysicalPnp.ClauseTriangleRepairWork
import PhysicalPnp.ClauseOccurrenceQuotientRaw

/-! Parse the ordinary spelled word, restrict a numeric name, densely pack
the residual clauses, then run the existing triangle solver. This avoids
writing and reparsing an intermediate file. The supplied pin and numeric
name comparisons use the indexed word-operation convention. -/
namespace PhysicalPnp.ClausePairBlindRestriction

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)
open SpectralRawFormula (Packed pack)
open SpectralRawSearch (Result)
open ClausePairBlindCover (cover flag data)

theorem record_bound [DecidableEq α] (F : CNF α) (u : α) (b : Bool) :
    LocalCNF.records (restrict F u b)≤LocalCNF.records F := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons c F ih =>
    cases kept : row u b c with
    | none =>
      simp only [restrict,List.filterMap_cons,kept] at ih ⊢
      change _≤1+c.length+LocalCNF.records F
      omega
    | some d =>
      have small : d.length≤c.length := by
        unfold row at kept
        split at kept
        · contradiction
        · cases kept; exact List.length_filter_le ..
      simp only [restrict,List.filterMap_cons,kept] at ih ⊢
      change 1+d.length+LocalCNF.records (List.filterMap (row u b) F)≤1+c.length+LocalCNF.records F
      omega

private theorem packed_records (F : CNF ℕ) : LocalCNF.records (pack F).formula=LocalCNF.records F := by
  simpa using congrArg LocalCNF.records (SpectralRawFormula.restore F)

private theorem parsed_records (w : Word) (F : CNF ℕ) (read : HistoryCNF.parse w=some F) :
    LocalCNF.records F≤w.length := by
  have hit : SpectralRawFormula.parse w=some (pack F) := by simp [SpectralRawFormula.parse,read]
  simpa only [packed_records] using (SpectralRawFormula.parameter_bounds w _ hit).2.2

def rawReport (w : Word) (u : ℕ) (b : Bool) : Meter (Option (CNF ℕ)) :=
  let parsed := ClauseLocalBlocks.parseNames w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some F =>
    let q := report F u b
    ⟨some q.value,parsed.work+q.work+1⟩

theorem raw_value (w : Word) (u : ℕ) (b : Bool) :
    (rawReport w u b).value=(HistoryCNF.parse w).map (fun F=>restrict F u b) := by
  cases h : HistoryCNF.parse w <;> simp [rawReport,ClauseLocalBlocks.parseNames_value,h,report_value]

theorem raw_work (w : Word) (u : ℕ) (b : Bool) :
    (rawReport w u b).work≤18*(w.length+1)^3+4*w.length+2 := by
  have p := ClauseLocalBlocks.parseNames_work w
  cases h : HistoryCNF.parse w with
  | none => simp only [rawReport,ClauseLocalBlocks.parseNames_value,h]; omega
  | some F =>
    have sz := parsed_records w F h
    have q := report_work F u b
    simp only [rawReport,ClauseLocalBlocks.parseNames_value,h]
    omega

/-- The whole metered computation shares the decoded residual and all
dense name indices. Its result contains the original numeric names. -/
def afterReport (w : Word) (u : ℕ) (b : Bool) : Meter (Option Result) :=
  let raw := rawReport w u b
  match raw.value with
  | none => ⟨none,raw.work+1⟩
  | some F =>
    let packed := ClauseLocalBlocks.packNames F
    let answer := ClauseTriangleRepair.loadReport packed.value
    ⟨answer.value,raw.work+packed.work+answer.work+2⟩

theorem after_value (w : Word) (u : ℕ) (b : Bool) :
    (afterReport w u b).value=(HistoryCNF.parse w).bind
      (fun F=>ClauseTriangleRepair.load (pack (restrict F u b))) := by
  cases parsed : HistoryCNF.parse w <;>
    simp [afterReport,raw_value,parsed,ClauseLocalBlocks.packNames_value,ClauseTriangleRepair.load_value]

theorem after_display (w : Word) (F : Formula n) (f : Fin (n+6) ↪ ℕ)
    (read : HistoryCNF.parse w=some ((cover F).relabel f)) :
    (afterReport w (f (flag n)) false).value=ClauseTriangleRepair.load (pack (F.relabel (f∘data))) := by
  rw [after_value,read]
  change ClauseTriangleRepair.load (pack (restrict ((cover F).relabel f) (f (flag n)) false))=_
  rw [relabel,cover_false,CNF.relabel_relabel]

theorem after_cover (F : Formula n) :
    (afterReport (HistoryCNF.serialize (cover F)) (flag n).val false).value=
      ClauseTriangleRepair.search (HistoryCNF.serialize F) := by
  change (afterReport _ (Fin.valEmbedding (flag n)) false).value=_
  rw [after_display _ F Fin.valEmbedding (HistoryCNF.parse_serialize _)]
  simp only [ClauseTriangleRepair.search,SpectralRawFormula.parse,HistoryCNF.parse_serialize,Option.map_some,
    Option.bind_some]
  rfl

private theorem loaded_bound (p : Packed) (L : ℕ) (nv : p.names.length≤L) (rs : LocalCNF.records p.formula≤L) :
    (ClauseTriangleRepair.loadReport p).work≤ClauseTriangleRepair.overhead L := by
  let es := ClauseImplicationTriangles.linked p.formula
  let G := ClauseEqualityQuotient.quotient es p.formula
  obtain ⟨rows,lits⟩ := LocalCNF.counts_le_records p.formula
  have cs := rows.trans rs
  have cells := lits.trans rs
  have number : es.length≤L :=
    (List.length_filter_le ..).trans ((List.length_filterMap_le ..).trans cs)
  have linkage := ClauseImplicationTriangles.linkedReport_work p.formula
  have graph : 20*(p.formula.length+1)^3≤20*(L+1)^3 := by gcongr
  have merging : (ClauseEqualityQuotient.prepare es p.formula).work≤15*(L+1)^2 := by
    rw [ClauseEqualityQuotient.prepare_work]
    change es.length*(4*p.names.length+8)+2*p.names.length+4*p.formula.length+4*(p.formula.map List.length).sum+3≤_
    have cross : es.length*(4*p.names.length+8)≤L*(4*L+8) := by gcongr
    nlinarith only [cross,nv,cs,cells,Nat.zero_le L,Nat.zero_le (L*L)]
  have qs : G.length≤L := (ClauseEqualityQuotient.clause_count ..).le.trans cs
  have gl : ClauseLocalBlocks.literals G≤L := by
    change ((ClauseEqualityQuotient.quotient es p.formula).map List.length).sum≤L
    rwa [ClauseEqualityQuotient.shape]
  have rest := ClauseRenamedRepair.run_work p.formula (ClauseEqualityQuotient.compile es) G L nv qs gl rs
  simp only [ClauseTriangleRepair.loadReport,ClauseImplicationTriangles.linkedReport_value,
    ClauseEqualityQuotient.prepare_value,ClauseTriangleRepair.overhead]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (linkage.trans graph) merging) rest) 2

def afterBound (L : ℕ) := 18*(L+1)^3+4*L+2+16*(L+1)^2+ClauseTriangleRepair.overhead L+2

theorem after_work (w : Word) (u : ℕ) (b : Bool) : (afterReport w u b).work≤afterBound w.length := by
  have p := raw_work w u b
  cases h : HistoryCNF.parse w with
  | none =>
    simp only [afterReport,raw_value,h,afterBound]
    change (rawReport w u b).work+1≤_
    omega
  | some F =>
    let G := restrict F u b
    have size : LocalCNF.records G≤w.length := (record_bound F u b).trans (parsed_records w F h)
    obtain ⟨cs,lits⟩ := LocalCNF.counts_le_records G
    have organize := ClauseLocalBlocks.packNames_work G w.length (cs.trans size) (lits.trans size)
    have done_ := loaded_bound (pack G) w.length ((SpectralRawFormula.arity_le G).trans (lits.trans size))
      ((packed_records G).le.trans size)
    simp only [afterReport,raw_value,h,Option.map_some,ClauseLocalBlocks.packNames_value,afterBound]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add p organize) done_) 2

theorem polynomial (w : Word) (u : ℕ) (b : Bool) :
    (afterReport w u b).work≤100000*(w.length+1)^4 := by
  apply (after_work w u b).trans
  unfold afterBound ClauseTriangleRepair.overhead ClauseRenamedRepair.workBound ClauseLocalAffineWork.solverBound
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

/-- A single successful flag probe on the covered occurrence ladder recovers
the previous solver's discrimination between the two syndromes. -/
theorem ladder (hb : 0<b) (a d : ClauseOverlapLadder.Word b) :
    let F := ClauseOccurrenceCycle.encode (ClauseOverlapLadder.formula a d) (ClauseOccurrenceQuotient.ladder_three a d)
    (afterReport (HistoryCNF.serialize (cover F)) (flag (ClauseOccurrenceCycle.sites (ClauseOverlapLadder.count b)
      (ClauseOverlapLadder.formula a d).length)).val false).value.isSome=true ↔
      ClauseOverlapLadder.total a=ClauseOverlapLadder.total d := by
  dsimp only
  rw [after_cover]
  exact ClauseOccurrenceQuotient.canonical_ladder hb a d

end PhysicalPnp.ClausePairBlindRestriction
