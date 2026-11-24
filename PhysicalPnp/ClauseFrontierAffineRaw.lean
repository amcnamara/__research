import PhysicalPnp.ClauseFrontierAffineWork
import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ClauseLocalBlocksNumeric

/-! The checked assignment uses the original numerical names, including raw
spellings with leading zeroes. Dense renaming on the mixed family preserves
the four coordinates read by the nonlinear clauses. -/
namespace PhysicalPnp.ClauseFrontierAffine

open Std.Sat (CNF)
open SpectralRawSearch (Result)

def witness (w : Word) : Option Result := do
  let p ← SpectralRawFormula.parse w
  let x ← (projected p.formula).result
  return ⟨p,x.get⟩

theorem witness_iff (w : Word) : (witness w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [←read_iff]; cases h : SpectralRawFormula.parse w with
  | none => simp [witness,read,h]
  | some p => cases e : (projected p.formula).result <;> simp [witness,read,h,e]

theorem witness_sound (w : Word) (r : Result) (found : witness w=some r) :
    ∃F,HistoryCNF.parse w=some F ∧ F.eval r.raw=true := by
  obtain ⟨p,hp,returned⟩ := Option.bind_eq_some.mp found
  obtain ⟨x,hx,mapped⟩ := Option.bind_eq_some.mp returned
  obtain rfl : (⟨p,x.get⟩ : Result)=r := Option.some.inj mapped
  obtain ⟨F,parsed,rfl⟩ := (SpectralRawFormula.parse_eq ..).mp hp
  refine ⟨F,parsed,(HotReadout.violations_zero ..).mp ?_⟩
  change HotReadout.violations F (SpectralRawFormula.extend _ x.get)=0
  rw [SpectralRawFormula.extend_energy]
  exact (EqualityChainCut.zero_violations ..).mpr (projected_sound _ x hx)

namespace Mixed

private theorem has_row (n : ℕ) (ans : Bool) (i : Fin (n+2)) :
    (gate i).row false false∈formula n ans := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨gate i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,List.mem_cons_self⟩

theorem full (n : ℕ) (ans : Bool) : ClauseOccurrenceQuotient.Full (formula n ans) := by
  intro a; obtain ⟨t,rfl⟩ := (numbering n).surjective a
  rcases t with k|j
  · obtain ⟨⟨lane,i⟩,rfl⟩ := (pairNumber n).surjective k
    refine ⟨_,has_row n ans i,?_⟩
    change side lane i∈[side 0 i,common n,side 1 i]
    fin_cases lane <;> simp
  · refine ⟨_,has_row n ans 0,?_⟩
    have zero : j=0 := Subsingleton.elim ..; subst j
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem renamed_residual (n : ℕ) (ans : Bool) (e : Fin (width n) ↪ Fin m) :
    residual ((formula n ans).relabel e)=(tail n ans).relabel e := by
  change residual ((core n++tail n ans).map (CNF.Clause.relabel e))=_
  rw [List.map_append]
  apply residual_append ((core n).relabel e) ((tail n ans).relabel e)
  · exact (ClauseLocalBlocks.small_rename e _).mpr (ClauseLocalBlocks.width_three _ (fun c h=>(gate_scope n c h).le))
  · exact (ClauseLocalBlocks.affine_rename e _).mpr (ClauseOverlapLadder.compile_by_scope _)
  · intro c hc; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    rw [ClauseLocalBlocks.scope_relabel,Finset.card_map,ClauseLocalBlocks.scope,block_names]
    have nd : (ports n).Nodup := by simp [ports]
    rw [List.toFinset_card_of_nodup nd]; exact Nat.lt_succ_self 3

theorem renamed_exposed (n : ℕ) (ans : Bool) (e : Fin (width n) ↪ Fin m) :
    (exposed ((formula n ans).relabel e)).length≤4 := by
  let F := (formula n ans).relabel e
  have nd : (exposed F).Nodup := List.nodup_dedup _
  rw [←List.toFinset_card_of_nodup nd]
  have sub : (exposed F).toFinset⊆(ports n).toFinset.map e := by
    intro j h
    simp only [List.mem_toFinset,exposed,List.mem_dedup,F,renamed_residual,List.mem_flatMap] at h
    obtain ⟨c,hc,mem⟩ := h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    change j∈((block n u).relabel e).map Prod.fst at mem
    have names : ClauseLocalBlocks.scope ((block n u).relabel e)=(ports n).toFinset.map e := by
      rw [ClauseLocalBlocks.scope_relabel,ClauseLocalBlocks.scope,block_names]
    exact names ▸ List.mem_toFinset.mpr mem
  exact (Finset.card_le_card sub).trans (by rw [Finset.card_map]; exact List.toFinset_card_le _)

/-- Works for every accepted spelling of these signed rows with any injective
numeric names. The cost is the fitted Gaussian and parameter-search phase after
extracting local scope tables; clause and name bounds also refer to raw bits. -/
theorem raw_budget (n : ℕ) (ans : Bool) (f : Fin (width n) ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some ((formula n ans).relabel f)) :
    ∃p,SpectralRawFormula.parse w=some p ∧
      (Work.evaluate p.formula).gaussianCalls≤5 ∧
      (Work.evaluate p.formula).largestSystem≤8*(4*(n+2)+10)+4 ∧
      (Work.evaluate p.formula).result.tested≤16 ∧
      (Work.evaluate p.formula).searchWork≤Work.budget (width n) (8*(4*(n+2)+10)) 4 (16*(n+2)+50) := by
  let F := formula n ans
  let p := SpectralRawFormula.pack (F.relabel f)
  obtain ⟨e,rename,_⟩ := ClauseOccurrenceQuotient.packing_names F (full n ans) f
  have seen : (exposed p.formula).length≤4 := rename ▸ renamed_exposed n ans e.toEmbedding
  have sites : p.names.length=width n := by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have rows : p.formula.length=4*(n+2)+10 := by rw [←rename]; simpa [CNF.relabel] using (sizes n ans).1
  have recs : LocalCNF.records p.formula=16*(n+2)+50 := by
    rw [←rename]
    simpa [LocalCNF.records,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def] using (sizes n ans).2
  have eSize := (constraints_size p.formula).trans (Nat.mul_le_mul_left 8 rows.le)
  obtain ⟨calls,sys,work⟩ := Work.search_budget p.formula (constraints p.formula) (exposed p.formula)
  refine ⟨p,by simp [SpectralRawFormula.parse,parsed,p,F],calls.trans (Nat.add_le_add_right seen 1),
    sys.trans (Nat.add_le_add eSize seen),?_,?_⟩
  · rw [Work.evaluate_value]; exact (exposed_budget _).trans (Nat.pow_le_pow_right (by decide) seen)
  · exact work.trans ((Work.budget_mono _ eSize seen recs.le).trans_eq (by rw [sites]))

theorem file_budget (n : ℕ) (ans : Bool) :
    ∃p,SpectralRawFormula.parse (HistoryCNF.serialize (formula n ans))=some p ∧
      (Work.evaluate p.formula).gaussianCalls≤5 ∧
      (Work.evaluate p.formula).largestSystem≤8*(4*(n+2)+10)+4 ∧
      (Work.evaluate p.formula).result.tested≤16 ∧
      (Work.evaluate p.formula).searchWork≤Work.budget (width n) (8*(4*(n+2)+10)) 4 (16*(n+2)+50) :=
  raw_budget n ans Fin.valEmbedding _ (HistoryCNF.parse_serialize _)

end Mixed
end PhysicalPnp.ClauseFrontierAffine
