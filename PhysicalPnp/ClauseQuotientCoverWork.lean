import PhysicalPnp.ClausePairEqualitiesWork

/-! Full public-word cost of measuring equalities, merging them, trying
signed repairs, rebuilding all original bits, and validating the answer. -/
namespace PhysicalPnp.ClauseQuotientCoverSearch

open ClauseEnergyPolynomial (Meter)
open ClauseEqualityQuotient (compile quotient prepare restoreReport)
open LocalReferenceSpin (Formula)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

def report (k : ℕ) (F : Formula n) : Meter (Option (Vector Bool n)) :=
  let edges := tiesReport F
  let merged := prepare edges.value F
  let job := ClauseCoverSearch.report k merged.value.2
  match job.value with
  | none => ⟨none,edges.work+merged.work+job.work+2⟩
  | some v =>
    let original := restoreReport merged.value.1 v
    let test := ClauseRepairRawWork.check original.value.get F
    ⟨if test.value then some original.value else none,
      edges.work+merged.work+job.work+original.work+test.work+4⟩

theorem value (k : ℕ) (F : Formula n) : (report k F).value=run k F := by
  let es := ties F
  cases found : ClauseCoverSearch.run k (quotient es F) with
  | none =>
    have out : run k F=none := by
      change (ClauseCoverSearch.run k (quotient es F)).map _=none
      rw [found]; rfl
    dsimp only [es] at found
    simp only [report,ties_value,ClauseEqualityQuotient.prepare_value,ClauseCoverSearch.value,found,out]
  | some v =>
    let out := (restoreReport (compile es) v).value
    have returned : run k F=some out := by
      change (ClauseCoverSearch.run k (quotient es F)).map _=some out
      rw [found]; rfl
    have valid := sound k F out returned
    simp only [report,ties_value,ClauseEqualityQuotient.prepare_value,ClauseCoverSearch.value]
    dsimp only [es] at found
    rw [found,returned]
    change (if (ClauseRepairRawWork.check out.get F).value then some out else none)=some out
    simp [(ClauseRepairRawWork.check_spec F out.get).1,valid]

private theorem merge_work (F : Formula n) (L : ℕ) (names : n≤L) (size : LocalCNF.records F≤L) :
    (prepare (ties F) F).work≤24*(L+1)^3 := by
  have len : (ties F).length≤n*n := (List.length_filter_le ..).trans_eq (pair_count n)
  have ⟨cs,ls⟩ := LocalCNF.counts_le_records F
  have rows := cs.trans size
  have lits : LocalReferenceSpin.literalCount F≤L := ls.trans size
  rw [ClauseEqualityQuotient.prepare_work]
  calc
    _≤L*L*(4*L+8)+2*L+4*L+4*L+3 := by
      have edges := len.trans (Nat.mul_le_mul names names)
      gcongr
    _≤24*(L+1)^3 := by ring_nf; omega

theorem work (k : ℕ) (F : Formula n) (L : ℕ) (names : n≤L) (size : LocalCNF.records F≤L) :
    (report k F).work≤1536*(L+1)^5+8^k*ClauseCoverSearch.nodeCost L := by
  let Q := quotient (ties F) F
  have qsize : LocalCNF.records Q≤L := by simpa [Q,quotient] using size
  have measure := ties_work F L names size
  have merge_ := merge_work F L names size
  have child := ClauseCoverSearch.work k Q L names qsize
  have room : 1024*(L+1)^5+24*(L+1)^3+4*n+1+(2*L+1)+4≤1536*(L+1)^5 := by
    ring_nf; omega
  simp only [report,ties_value,ClauseEqualityQuotient.prepare_value]
  cases (ClauseCoverSearch.report k Q).value with
  | none =>
    change (tiesReport F).work+_+(ClauseCoverSearch.report k Q).work+2≤_
    omega
  | some v =>
    let out := restoreReport (compile (ties F)) v
    have checked := (ClauseRepairRawWork.check_spec F out.value.get).2
    have copied : out.work=4*n+1 := rfl
    change (tiesReport F).work+_+(ClauseCoverSearch.report k Q).work+out.work+
      (ClauseRepairRawWork.check out.value.get F).work+4≤_
    omega

def rawReport (k : ℕ) (w : Word) : Meter (Option Result) :=
  let input := ClauseLocalBlocks.parsePacked w
  match input.value with
  | none => ⟨none,input.work+1⟩
  | some p =>
    let out := report k p.formula
    ⟨out.value.map (fun v=>⟨p,v.get⟩),input.work+out.work+2⟩

theorem raw_value (k : ℕ) (w : Word) : (rawReport k w).value=search k w := by
  cases h : SpectralRawFormula.parse w <;> simp [rawReport,search,ClauseLocalBlocks.parsePacked_value,value,h]

theorem raw_work (k : ℕ) (w : Word) :
    (rawReport k w).work≤2048*(w.length+1)^5+8^k*ClauseCoverSearch.nodeCost w.length := by
  let L := w.length
  have parse := ClauseLocalBlocks.parsePacked_work w
  change _≤35*(L+1)^3 at parse
  have slack : 35*(L+1)^3+2+1536*(L+1)^5≤2048*(L+1)^5 := by ring_nf; omega
  change _≤2048*(L+1)^5+8^k*ClauseCoverSearch.nodeCost L
  cases h : SpectralRawFormula.parse w with
  | none => simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]; omega
  | some p =>
    obtain ⟨n,_,size⟩ := SpectralRawFormula.parameter_bounds w p h
    have cost := work k p.formula L n size
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    omega

theorem logarithmic (w : Word) :
    (rawReport (ClauseCoverSearch.depth w) w).work≤2560*(w.length+1)^6 := by
  have bits : 2^ClauseCoverSearch.depth w≤w.length+1 := Nat.log2_self_le (by omega)
  have base : 8^ClauseCoverSearch.depth w≤(w.length+1)^3 := by
    have h : 8^ClauseCoverSearch.depth w=(2^ClauseCoverSearch.depth w)^3 := by
      rw [←Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    rw [h]; exact Nat.pow_le_pow_left bits 3
  apply (raw_work _ _).trans
  change 2048*_+_*(512*_)≤_
  calc
    _≤2048*(w.length+1)^5+(w.length+1)^3*(512*(w.length+1)^3) := by gcongr
    _≤_ := by ring_nf; omega

end PhysicalPnp.ClauseQuotientCoverSearch
