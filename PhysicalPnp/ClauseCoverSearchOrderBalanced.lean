import PhysicalPnp.ClauseCoverSearchOrderYes
import PhysicalPnp.ClausePureRepairRaw

/-! Each private triple gets both the all-positive and all-negative clause.
A mixed assignment on each block satisfies the input. Every variable appears
in both polarities and the first successful public search depth is exact. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open ClauseLocalBlocks (Presentation)
open SpectralRawFormula (pack)
open private rowPartner from PhysicalPnp.ClauseOccurrenceQuotientPacking
open private literal_names from PhysicalPnp.ClausePairBlindPinRaw
open private identity from PhysicalPnp.ClauseCoverSearchOrderRaw

def negativeTriple (g : Fin (k+1)) : CNF.Clause (Fin (siteCount k)) := List.ofFn (fun j : Fin 3=>(place g j,false))

def balanced (k : ℕ) : Formula (siteCount k) :=
  (List.finRange (k+1)).flatMap (fun g=>[triple g,negativeTriple g])

def balancedWord (k : ℕ) := HistoryCNF.serialize (balanced k)

theorem balanced_template (k : ℕ) : Template k (balanced k) := by
  refine ⟨fun g=>List.mem_flatMap.mpr ⟨g,List.mem_finRange g,by simp⟩,?_⟩
  intro c hc
  obtain ⟨g,_,hc⟩ := List.mem_flatMap.mp hc
  rcases (show c=triple g ∨ c=negativeTriple g by simpa using hc) with rfl|rfl <;> exact ⟨g,rfl⟩

theorem both_signs (k : ℕ) (v : Fin (siteCount k)) (b : Bool) : ∃c∈balanced k,(v,b)∈c := by
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv (m:=k+1) (n:=3)).surjective v
  cases b
  · exact ⟨negativeTriple g,List.mem_flatMap.mpr ⟨g,List.mem_finRange g,by simp⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  · exact ⟨triple g,(balanced_template k).1 g,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

theorem balanced_models (k : ℕ) : HistoryCNF.BinarySAT (balancedWord k) := by
  apply (HistoryCNF.serialize_sat_iff _).mpr
  let x (v : Fin (siteCount k)) := decide (((finProdFinEquiv (m:=k+1) (n:=3)).symm v).2=0)
  have atSite (g : Fin (k+1)) (j : Fin 3) : x (place g j)=decide (j=0) := by
    change decide ((finProdFinEquiv.symm (finProdFinEquiv (g,j))).2=0)=_
    rw [Equiv.symm_apply_apply]
  refine ⟨x,List.all_eq_true.mpr ?_⟩
  intro c hc
  obtain ⟨g,_,two⟩ := List.mem_flatMap.mp hc
  rcases (show c=triple g ∨ c=negativeTriple g by simpa using two) with rfl|rfl
  · exact List.any_eq_true.mpr ⟨_,List.mem_ofFn.mpr ⟨(0 : Fin 3),rfl⟩,by simp [atSite]⟩
  · exact List.any_eq_true.mpr ⟨_,List.mem_ofFn.mpr ⟨(1 : Fin 3),rfl⟩,by simp [atSite]⟩

theorem balanced_clauses (k : ℕ) : (balanced k).length=2*(k+1) := by
  simp [balanced,List.length_flatMap,Nat.mul_comm]

theorem balanced_bits (k : ℕ) :
    (balancedWord k).length≤1+(2*(siteCount k).size+3)*(8*(k+1)) := by
  have size := HistoryCNF.serialize_length (balanced k)
  have counts : (balanced k).map (fun c=>1+c.length)=(balanced k).map (fun _=>4) := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨g,same⟩ := (balanced_template k).2 c hc
    have len : c.length=3 := by simpa [triple] using congrArg List.length same
    rw [len]
  simpa [balancedWord,LocalCNF.records,counts,balanced_clauses,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using size

theorem balanced_log_miss (k : ℕ) (large : 16≤k) : let w := balancedWord k
    HistoryCNF.BinarySAT w ∧ ClauseCoverSearch.search (ClauseCoverSearch.depth w) w=none ∧
      6^(ClauseCoverSearch.depth w)≤(ClauseCoverSearch.rawReport (ClauseCoverSearch.depth w) w).work := by
  let w := balancedWord k
  have size := balanced_bits k
  have digits : (siteCount k).size≤(k+1)*3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have addr := Nat.mul_le_mul_right (8*(k+1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 digits) 3)
  have enough : ClauseCoverSearch.depth w≤k := log_budget k large w (by dsimp [w]; nlinarith)
  have h := raw_miss k _ enough _ (balanced_template k) (Equiv.refl _) _ (identity _) Fin.valEmbedding _
    (HistoryCNF.parse_serialize _)
  exact ⟨balanced_models k,h.1,h.2.2⟩

/-- For the preceding obstruction one more level suffices. The proof
exhibits one cover site per triple. The reader still receives just its input. -/
theorem raw_at_threshold (k t : ℕ) (enough : k+1≤t) (F : Formula (siteCount k)) (shape : Template k F)
    (e : Fin (siteCount k) ≃ Fin m) (G : Formula m) (view : Presentation e F G)
    (f : Fin m ↪ ℕ) (w : Word) (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    (ClauseCoverSearch.search t w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  obtain ⟨d,H,outer,inner⟩ := ClauseOccurrenceQuotient.packed_as_presentation e F G view (template_full k F shape) f
  let names := Finset.univ.image (fun g : Fin (k+1)=>d (place g 0))
  have number : names.card≤k+1 := Finset.card_image_le.trans (by simp)
  have parsed : SpectralRawFormula.parse w=some (pack (G.relabel f)) := by simp [SpectralRawFormula.parse,spelling]
  apply ClauseCoverSearch.on_cover t w _ parsed names (number.trans enough)
  intro c hc
  have back : List.Forall₂ List.Perm _ H := List.Forall₂.flip (inner.imp (fun _ _ p=>p.symm))
  obtain ⟨q,mq,perm⟩ := rowPartner back hc
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp (outer.mem_iff.mpr mq)
  obtain ⟨g,same⟩ := shape.2 r mr
  have len : c.length=3 := by
    rw [perm.length_eq]
    simpa [triple,CNF.Clause.relabel] using congrArg List.length same
  have used : d (place g 0)∈c.map Prod.fst := by
    rw [(perm.map Prod.fst).mem_iff]
    change _∈(r.relabel d.toEmbedding).map Prod.fst
    rw [literal_names,same]
    exact List.mem_map_of_mem ((triple_mem ..).mpr ⟨0,rfl⟩)
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp used
  have shorter : (c.filter (fun l=>decide (l.1∉names))).length<c.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨l,hl,by simp [names,eq]⟩
  omega

theorem balanced_exact_depth (k t : ℕ) : (ClauseCoverSearch.search t (balancedWord k)).isSome=true ↔ k+1≤t := by
  by_cases enough : k+1≤t
  · have h := raw_at_threshold k t enough _ (balanced_template k) (Equiv.refl _) _ (identity _) Fin.valEmbedding _
      (HistoryCNF.parse_serialize _)
    exact ⟨fun _=>enough,fun _=>h.mpr (balanced_models k)⟩
  · have h := raw_miss k t (by omega) _ (balanced_template k) (Equiv.refl _) _ (identity _) Fin.valEmbedding _
      (HistoryCNF.parse_serialize _)
    simp [balancedWord,h.1,enough]

theorem matched_exact_depth (k t : ℕ) :
    (ClauseCoverSearch.search t (word k true)).isSome=true ↔ k+1≤t := by
  by_cases enough : k+1≤t
  · have h := raw_at_threshold k t enough _ (family_template k true) (Equiv.refl _) _ (identity _) Fin.valEmbedding _
      (HistoryCNF.parse_serialize _)
    exact ⟨fun _=>enough,fun _=>h.mpr ((raw_decision k true).mpr rfl)⟩
  · simp [(yes_miss k t (by omega)).2.1,enough]

theorem pure_exact_depth (k t : ℕ) : (ClausePureRepair.search t (balancedWord k)).isSome=true ↔ k+1≤t := by
  let p := pack ((balanced k).relabel Fin.valEmbedding)
  have parsed : SpectralRawFormula.parse (balancedWord k)=some p :=
    by simp [balancedWord,SpectralRawFormula.parse,HistoryCNF.parse_serialize,p]
  obtain ⟨e,renamed,_⟩ := ClauseOccurrenceQuotient.packing_names (balanced k)
    (template_full k _ (balanced_template k)) Fin.valEmbedding
  have off (i : Fin p.names.length) : ClausePureRepair.pin p.formula i=none := by
    obtain ⟨v,rfl⟩ := e.surjective i
    change ClausePureRepair.pin (pack _).formula (e v)=none
    rw [←renamed]
    change ClausePureRepair.pin ((balanced k).relabel e.toEmbedding) (e.toEmbedding v)=none
    rw [ClausePureRepair.pin_relabel]
    have hi (b : Bool) := (ClausePureRepair.occurs_iff _ v b).mpr (both_signs k v b)
    simp [ClausePureRepair.pin,hi,ClausePureRepair.choose]
  have same : ClausePureRepair.residual p.formula=p.formula := by
    rw [ClausePureRepair.residual_eq]
    apply List.filter_eq_self.mpr
    intro c _
    simp [ClausePureRepair.discharged,off]
  rw [←balanced_exact_depth]
  simp [ClausePureRepair.search,ClausePureRepair.load,ClauseCoverSearch.search,ClauseCoverSearch.load,
    parsed,ClausePureRepair.returns,same]

end PhysicalPnp.ClauseCoverSearchOrder
