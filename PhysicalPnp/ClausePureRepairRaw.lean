import PhysicalPnp.ClausePureRepairFamily
import PhysicalPnp.ClausePureRepairTransport

/-! Start with the ordinary binary file, pack the names that occur, run
the pure sweep and cover search, then return a witness on the original
numeric names. The matched program can be presented in any order. -/
namespace PhysicalPnp.ClausePureRepair

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open SpectralRawFormula (Packed pack)
open SpectralRawSearch (Result)
open ClauseCoverSearchFamily (NamedCover denseNames)
open ClauseLocalBlocks (packedNames Presentation)

def load (k : ℕ) (p : Packed) : Option Result := (run k p.formula).map (fun v => ⟨p,v.get⟩)

def search (k : ℕ) (w : Word) := (SpectralRawFormula.parse w).bind (load k)

theorem certificate (k : ℕ) (w : Word) (r : Result) (hit : search k w=some r) :
    (∃ F : CNF ℕ, HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
      IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨p,parsed,loaded⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp loaded
  exact ClauseRepairRaw.verified_result _ _ parsed (sound k p.formula v found)

private theorem length_relabel [DecidableEq α] [DecidableEq β] (f : α→β)
    (s : Finset α) (t : Finset β) (e : ∀i, f i∈t ↔ i∈s) (c : CNF.Clause α) :
    ((c.relabel f).filter (fun l => decide (l.1∉t))).length=
      (c.filter (fun l => decide (l.1∉s))).length := by
  simp only [CNF.Clause.relabel,List.filter_map,List.length_map,Function.comp_def,e]

theorem packed_residual_cover (F : CNF ℕ) (t : Finset ℕ) (cover : NamedCover t (prune (pin F) F)) :
    (denseNames F t).card≤t.card ∧ ClauseCoverSearch.Covers (denseNames F t) (residual (pack F).formula) := by
  have ids (i) : packedNames F i∈t ↔ i∈denseNames F t := by simp [denseNames]
  refine ⟨Finset.card_le_card_of_injOn (packedNames F) (fun i hi => (ids i).mpr hi)
    (packedNames F).injective.injOn,?_⟩
  have restored : (residual (pack F).formula).relabel (packedNames F)=prune (pin F) F := by
    have original : (pack F).formula.relabel (packedNames F)=F := SpectralRawFormula.restore F
    rw [residual_eq,← prune_relabel,original]
  intro c hc
  rw [← length_relabel (packedNames F) _ _ ids]
  apply cover
  rw [← restored]
  exact List.mem_map_of_mem hc

theorem raw_on_cover (k : ℕ) (F : Formula n) (s : Finset (Fin n)) (size : s.card≤k)
    (cover : ClauseCoverSearch.Covers s (residual F)) (f : Fin n ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some (F.relabel f)) :
    (search k w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  have named : NamedCover (s.map f) (prune (pin (F.relabel f)) (F.relabel f)) := by
    rw [prune_relabel,← residual_eq]
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    rw [length_relabel f s _ (fun _ => Finset.mem_map' f)]
    exact cover d hd
  let p := pack (F.relabel f)
  have parsed : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,spelling,p]
  obtain ⟨bound,small⟩ := packed_residual_cover (F.relabel f) (s.map f) named
  have returned : (search k w).isSome=(run k p.formula).isSome := by simp [search,parsed,load]
  have number : (denseNames (F.relabel f) (s.map f)).card≤k := by simpa using bound.trans ((Finset.card_map ..).le.trans size)
  rw [returned,on_cover k p.formula _ number small]
  rw [SpectralRawFormula.parse_sat]
  simp [parsed]

theorem file (k : ℕ) (spare : Bool) :
    (search 1 (ClauseCoverSearchOrder.word k spare)).isSome=spare := by
  apply Bool.eq_iff_iff.mpr
  exact (raw_on_cover 1 _ _ (by simp) (family_cover k spare) Fin.valEmbedding _
    (HistoryCNF.parse_serialize _)).trans (ClauseCoverSearchOrder.raw_decision k spare)

theorem presented_file (k : ℕ) (spare : Bool) (e : Fin (ClauseCoverSearchOrder.siteCount k) ≃ Fin d)
    (G : Formula d) (p : Presentation e (ClauseCoverSearchOrder.formula k spare) G)
    (f : Fin d ↪ ℕ) (w : Word) (spelling : HistoryCNF.parse w=some (G.relabel f)) :
    (search 1 w).isSome=spare := by
  let s : Finset (Fin (ClauseCoverSearchOrder.siteCount k)) := {ClauseCoverSearchOrder.place 0 0}
  have cover := ClauseCoverSearchFamily.covered_presentation e _ _ (presented e _ G p) s (family_cover k spare)
  apply Bool.eq_iff_iff.mpr
  rw [raw_on_cover 1 G _ (by simp [s]) cover f w spelling, ← ClauseCoverSearchOrder.family_models k spare]
  simp only [HistoryCNF.BinarySAT,spelling,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨x,valid⟩
    exact ⟨(x∘f)∘e,(ClausePairBlindPin.presented_eval e _ G p (x∘f)) ▸ (CNF.eval_relabel f x G) ▸ valid⟩
  · rintro ⟨x,valid⟩
    let y := x∘e.symm
    let z := Function.extend f y (fun _ => false)
    have lifted : z∘f=y := Function.extend_comp f.injective _ _
    have cancel : y∘e=x := by funext i; simp [y]
    refine ⟨z,?_⟩
    rw [CNF.eval_relabel,lifted,ClausePairBlindPin.presented_eval e _ G p,cancel]
    exact valid

end PhysicalPnp.ClausePureRepair
