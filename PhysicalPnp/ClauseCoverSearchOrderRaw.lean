import PhysicalPnp.ClauseCoverSearchOrder
import PhysicalPnp.ClauseCoverSearchOrderFamily
import PhysicalPnp.ClauseCoverSearchBudget
import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ClausePairBlindPinRaw
import PhysicalPnp.ClauseOverlapLadderShape

/-! Every presentation of the growing no file, including its actual dense
coordinate assignment, forces the same full leaf count. The final inequality
charges the published meter starting at the first bit of the raw file. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open ClauseLocalBlocks (Presentation)
open ClauseOccurrenceQuotient (Full)
open SpectralRawFormula (Packed pack)
open private rowPartner from PhysicalPnp.ClauseOccurrenceQuotientPacking
open private literal_names from PhysicalPnp.ClausePairBlindPinRaw
open private encoded_shape from PhysicalPnp.ClauseOverlapLadderShape

theorem mounted (k : ℕ) (spare : Bool) (g : Fin (k+1)) : triple g∈formula k spare := by
  refine Fin.cases ?_ (fun i=>List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)) g
  have member : ClauseOverlapCube.clause 0∈ClauseOverlapCube.formula spare := by cases spare <;> decide
  have same : (ClauseOverlapCube.clause 0).relabel (place (0 : Fin (k+1)))=triple (0 : Fin (k+1)) := rfl
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,member,same⟩)

theorem all_names (k : ℕ) (spare : Bool) : Full (formula k spare) := by
  intro v
  obtain ⟨⟨g,j⟩,rfl⟩ := (finProdFinEquiv (m:=k+1) (n:=3)).surjective v
  exact ⟨triple g,mounted k spare g,(triple_mem ..).mpr ⟨j,rfl⟩⟩

theorem presentation_packing (k : ℕ) (spare : Bool) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (view : Presentation e (formula k spare) G) : ∃W : Packing G,W.rows.card=k+1 := by
  classical
  obtain ⟨H,outer,inner⟩ := view
  have copy (g : Fin (k+1)) : ∃d∈G,((triple g).relabel e).Perm d :=
    rowPartner inner (outer.mem_iff.mp (List.mem_map.mpr ⟨_,mounted k spare g,rfl⟩))
  choose rows inside perm using copy
  have coords (g : Fin (k+1)) (v : Fin m) : v∈(rows g).map Prod.fst ↔ ∃j,e (place g j)=v := by
    rw [←((perm g).map Prod.fst).mem_iff]
    change v∈((triple g).relabel e.toEmbedding).map Prod.fst ↔ _
    rw [literal_names,List.mem_map]
    exact ⟨fun ⟨u,mem,eq⟩=>by obtain ⟨j,rfl⟩ := (triple_mem ..).mp mem; exact ⟨j,eq⟩,
      fun ⟨j,eq⟩=>⟨_,(triple_mem ..).mpr ⟨j,rfl⟩,eq⟩⟩
  have disjoint (g h : Fin (k+1)) (v : Fin m) (a : v∈(rows g).map Prod.fst) (b : v∈(rows h).map Prod.fst) : g=h := by
    obtain ⟨i,hi⟩ := (coords g v).mp a
    obtain ⟨j,hj⟩ := (coords h v).mp b
    exact (place_eq (e.injective (hi.trans hj.symm))).1
  have inj : Function.Injective rows := by
    intro g h same
    have mem := (coords g _).mpr ⟨(0 : Fin 3),rfl⟩
    exact disjoint g h _ mem (same ▸ mem)
  let W : Packing G := {
    rows := Finset.univ.image rows
    present := by rintro _ hc; obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc; exact inside g
    long := by
      rintro _ hc
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc
      rw [←(perm g).length_eq]
      simp [triple,CNF.Clause.relabel]
    unique := by
      rintro _ hc _ hd v hv h'v
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hd
      exact congrArg rows (disjoint g h v hv h'v) }
  exact ⟨W,by simp [W,Finset.card_image_of_injective _ inj]⟩

theorem presented_tree (k t : ℕ) (budget : t≤k+1) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (view : Presentation e (formula k false) G) : trace t G=⟨none,6^t⟩ := by
  obtain ⟨W,number⟩ := presentation_packing k false e G view
  apply full_tree t G W (number ▸ budget)
  rintro ⟨x,h⟩
  rw [ClausePairBlindPin.presented_eval e _ _ view] at h
  exact Bool.noConfusion ((family_models k false).mp ⟨_,h⟩)

private theorem identity (F : Formula m) : Presentation (Equiv.refl _) F F := by
  have same (L : Formula m) : List.Forall₂ List.Perm L L := by
    induction L with
    | nil => exact .nil
    | cons c cs ih => exact .cons (.refl _) ih
  exact ⟨F,by change (F.relabel id).Perm F; simp,same F⟩

theorem raw_presented (k t : ℕ) (budget : t≤k+1) (e : Fin (siteCount k) ≃ Fin m) (G : Formula m)
    (view : Presentation e (formula k false) G) (f : Fin m ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    ClauseCoverSearch.search t w=none ∧
      trace t (pack (G.relabel f)).formula=⟨none,6^t⟩ ∧ 6^t≤(ClauseCoverSearch.rawReport t w).work := by
  obtain ⟨d,packedView⟩ := ClauseOccurrenceQuotient.packed_as_presentation e _ G view (all_names k false) f
  have counted := presented_tree k t budget d _ packedView
  have no := congrArg ClauseEnergyPolynomial.Meter.value counted
  simp only [trace_value] at no
  have work := trace_le_work t (pack (G.relabel f)).formula
  rw [counted] at work
  have parsed : SpectralRawFormula.parse w=some (pack (G.relabel f)) := by simp [SpectralRawFormula.parse,spelling]
  refine ⟨by simp [ClauseCoverSearch.search,ClauseCoverSearch.load,parsed,no],counted,?_⟩
  simp only [ClauseCoverSearch.rawReport,ClauseLocalBlocks.parsePacked_value,parsed]
  exact work.trans (by omega)

theorem raw_tree (k t : ℕ) (budget : t≤k+1) :
    ClauseCoverSearch.search t (word k false)=none ∧ 6^t≤(ClauseCoverSearch.rawReport t (word k false)).work := by
  have h := raw_presented k t budget (Equiv.refl _) _ (identity _) Fin.valEmbedding _ (HistoryCNF.parse_serialize _)
  exact ⟨h.1,h.2.2⟩

theorem matched_length (k : ℕ) : (word k true).length=(word k false).length := by
  rw [word,word,encoded_shape,encoded_shape]
  exact congrArg _ (shape k)

end PhysicalPnp.ClauseCoverSearchOrder
