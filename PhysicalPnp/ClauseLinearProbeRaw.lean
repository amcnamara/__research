import PhysicalPnp.ClauseLinearProbe
import PhysicalPnp.ClausePairBlindPinRaw
import PhysicalPnp.ClausePairProbeWork
import PhysicalPnp.ClauseLocalBlocksPack

/-! The public conditional-refutation result survives sparse numeric names,
variable-length spellings, and reordered clauses and literals. The option
records whether the raw word parsed. A true answer certifies unsatisfiability. -/
namespace PhysicalPnp.ClauseLinearProbe

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope Presentation packedNames)
open SpectralRawFormula (Packed pack)
open private literal_names scopes_perm from PhysicalPnp.ClausePairBlindPinRaw

private theorem overlap_relabel (e : α ↪ β) (c d : CNF.Clause α) :
    OverlapOne (c.relabel e) (d.relabel e) ↔ OverlapOne c d := by
  change (∀ i∈(c.relabel e).map Prod.fst,i∈(d.relabel e).map Prod.fst →
    ∀j∈(c.relabel e).map Prod.fst,j∈(d.relabel e).map Prod.fst → j=i) ↔ _
  rw [literal_names,literal_names]
  constructor
  · intro h i ic id j jc jd
    exact e.injective (h (e i) (List.mem_map_of_mem ic) (List.mem_map_of_mem id) (e j)
      (List.mem_map_of_mem jc) (List.mem_map_of_mem jd))
  · intro h i ic id j jc jd
    obtain ⟨u,uc,rfl⟩ := List.mem_map.mp ic
    obtain ⟨v,vc,rfl⟩ := List.mem_map.mp jc
    exact congrArg e (h u uc (by simpa only [List.mem_map_of_injective e.injective] using id) v vc
      (by simpa only [List.mem_map_of_injective e.injective] using jd))

theorem shape_rename (e : α ↪ β) (F : CNF α) :
    (Proper (F.relabel e) ∧ Linear (F.relabel e)) ↔ Proper F ∧ Linear F := by
  have one (c : CNF.Clause α) : (names (c.relabel e)).Nodup ∧ (c.relabel e).length=3 ↔
      (names c).Nodup ∧ c.length=3 := by
    unfold names
    rw [literal_names,List.nodup_map_iff e.injective]
    simp [CNF.Clause.relabel]
  have all : Proper (F.relabel e) ↔ Proper F := by
    refine ⟨fun h c hc=>(one c).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)),?_⟩
    rintro h _ row
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp row
    exact (one c).mpr (h c hc)
  rw [all]
  apply and_congr_right
  intro _
  change (F.map (CNF.Clause.relabel e)).Pairwise OverlapOne ↔ F.Pairwise OverlapOne
  rw [List.pairwise_map]
  exact ⟨fun h=>h.imp (fun v=>(overlap_relabel e _ _).mp v),
    fun h=>h.imp (fun v=>(overlap_relabel e _ _).mpr v)⟩

private def overlapSets (s t : Finset α) : Prop :=
  ∀ i∈s,i∈t → ∀ j∈s,j∈t → j=i

private theorem linear_scopes [DecidableEq α] (F : CNF α) :
    Linear F ↔ (F.map scope).Pairwise overlapSets := by
  simp only [Linear,List.pairwise_map,overlapSets,scope,List.mem_toFinset]
  rfl

theorem shape_presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (view : Presentation e F G) :
    (Proper G ∧ Linear G) ↔ Proper F ∧ Linear F := by
  obtain ⟨H,outer,inner⟩ := view
  have changeOrder {A B : Formula m} (o : A.Perm B) : Proper A ↔ Proper B :=
    ⟨fun h c hc=>h c (o.mem_iff.mpr hc),fun h c hc=>h c (o.mem_iff.mp hc)⟩
  have changeLiterals {A B : Formula m} (p : List.Forall₂ List.Perm A B) : Proper A ↔ Proper B := by
    induction p with
    | nil => rfl
    | cons perm _ ih => simp only [Proper,List.forall_mem_cons,names,(perm.map Prod.fst).nodup_iff,perm.length_eq] at ih ⊢
                        rw [ih]
  have lh : Linear H ↔ Linear G := by rw [linear_scopes,linear_scopes,scopes_perm inner]
  have lo : Linear (F.relabel e) ↔ Linear H := outer.pairwise_iff (fun h=>overlap_symmetric h)
  exact ((changeLiterals inner).symm.and lh.symm).trans
    (((changeOrder outer).symm.and lo.symm).trans (shape_rename e.toEmbedding F))

theorem packed_shape (F : CNF ℕ) : (Proper (pack F).formula ∧ Linear (pack F).formula) ↔
    Proper F ∧ Linear F := by
  have restored : (pack F).formula.relabel (packedNames F)=F := SpectralRawFormula.restore F
  have same := (shape_rename (packedNames F) (pack F).formula).symm
  rwa [restored] at same

def rawRefutes (w : Word) : Option Bool :=
  (SpectralRawFormula.parse w).map (fun p=>ClausePairProbe.refutes p.formula)

theorem malformed (w : Word) (h : HistoryCNF.parse w=none) : rawRefutes w=none := by
  simp [rawRefutes,SpectralRawFormula.parse,h]

theorem raw_sound (w : Word) (h : rawRefutes w=some true) : ¬HistoryCNF.BinarySAT w := by
  rintro sat
  obtain ⟨p,parsed,x,model⟩ := (SpectralRawFormula.parse_sat w).mp sat
  simp [rawRefutes,parsed] at h
  exact ClausePairProbe.refutes_sound _ h ⟨x,model⟩

theorem packed_false (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (proper : Proper p.formula) (linear : Linear p.formula) : rawRefutes w=some false := by
  simp [rawRefutes,parsed,refutes_false p.formula proper linear]

theorem raw_false (w : Word) (F : CNF ℕ) (spelling : HistoryCNF.parse w=some F)
    (proper : Proper F) (linear : Linear F) : rawRefutes w=some false := by
  have h := (packed_shape F).mpr ⟨proper,linear⟩
  exact packed_false w (pack F) (by simp [SpectralRawFormula.parse,spelling]) h.1 h.2

theorem presented_false (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (view : Presentation e F G)
    (f : Fin m ↪ ℕ) (w : Word) (spelling : HistoryCNF.parse w=some (G.relabel f))
    (proper : Proper F) (linear : Linear F) : rawRefutes w=some false := by
  have h := (shape_rename f G).mpr ((shape_presented e F G view).mpr ⟨proper,linear⟩)
  exact raw_false w _ spelling h.1 h.2

theorem serialized_false (F : Formula n) (proper : Proper F) (linear : Linear F) :
    rawRefutes (HistoryCNF.serialize F)=some false := by
  have h := (shape_rename Fin.valEmbedding F).mpr ⟨proper,linear⟩
  exact raw_false _ _ (HistoryCNF.parse_serialize F) h.1 h.2

open ClauseEnergyPolynomial (Meter)

/-- Read the two exclusion bits at each numbered site until a double
exclusion appears. Each visited site costs a table read and two bit tests. -/
private def checkSites (v : Vector (Bool×Bool) n) : List (Fin n)→Meter Bool
  | [] => ⟨false,1⟩
  | i::is =>
    let p := v.get i
    if p.1 && p.2 then ⟨true,3⟩ else
      let tail := checkSites v is
      ⟨tail.value,3+tail.work⟩

private theorem check_value (v : Vector (Bool×Bool) n) (is : List (Fin n)) :
    (checkSites v is).value=is.any (fun i=>(v.get i).1 && (v.get i).2) := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : (v.get i).1 && (v.get i).2 <;> simp [checkSites,h,ih]

private theorem check_work (v : Vector (Bool×Bool) n) (is : List (Fin n)) :
    (checkSites v is).work≤3*is.length+1 := by
  induction is with
  | nil => exact Nat.le_refl 1
  | cons i is ih =>
    cases h : (v.get i).1 && (v.get i).2 <;> simp [checkSites,h,Nat.mul_succ]
    omega

private def loaded (p : Packed) : Meter Bool :=
  let answers := ClausePairProbe.scanReport p.formula
  let checked := checkSites answers.value (List.finRange p.names.length)
  ⟨checked.value,answers.work+checked.work+p.names.length+1⟩

private theorem loaded_value (p : Packed) : (loaded p).value=ClausePairProbe.refutes p.formula := by
  simp [loaded,check_value,ClausePairProbe.scan_value,ClausePairProbe.refutes]

/-- One parse, one dense compression and a single eager table of both signed
binary decisions at every site. Costs include enumerating and checking sites. -/
def rawReport (w : Word) : Meter (Option Bool) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let ran := loaded p
    ⟨some ran.value,parsed.work+ran.work+1⟩

theorem raw_value (w : Word) : (rawReport w).value=rawRefutes w := by
  cases h : SpectralRawFormula.parse w <;> simp [rawReport,rawRefutes,ClauseLocalBlocks.parsePacked_value,h,loaded_value]

private theorem loaded_work (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p) :
    (loaded p).work≤1+w.length*(2*ClausePairProbe.probeBudget w.length w.length w.length+3)+4*w.length+2 := by
  obtain ⟨nv,cs,rs⟩ := SpectralRawFormula.parameter_bounds w p parsed
  have budget : ClausePairProbe.probeBudget p.names.length p.formula.length (LocalCNF.records p.formula)≤
      ClausePairProbe.probeBudget w.length w.length w.length := by
    unfold ClausePairProbe.probeBudget ClausePairProbe.binaryBudget
    gcongr
  have scan := ClausePairProbe.scan_work p.formula
  have reading := check_work (ClausePairProbe.scanReport p.formula).value (List.finRange p.names.length)
  rw [List.length_finRange] at reading
  have counted : p.names.length*(2*ClausePairProbe.probeBudget p.names.length p.formula.length (LocalCNF.records p.formula)+3)≤
      w.length*(2*ClausePairProbe.probeBudget w.length w.length w.length+3) := by gcongr
  dsimp only [loaded]
  omega

theorem raw_work (w : Word) : (rawReport w).work≤512*(w.length+1)^4 := by
  have reading := ClauseLocalBlocks.parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none =>
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    ring_nf at reading ⊢
    omega
  | some p =>
    have running := loaded_work w p h
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    unfold ClausePairProbe.probeBudget ClausePairProbe.binaryBudget at running
    ring_nf at reading running ⊢
    omega

end PhysicalPnp.ClauseLinearProbe
