import PhysicalPnp.ClauseEvenPadBarriers
import PhysicalPnp.ClauseEvenPadDegree
import PhysicalPnp.ClausePureRepairTransport

/-! Dense occurrence packing can discard unused names. Every site it keeps
has a source name with the same positive and negative observations and the
same literal multiplicity. This suffices to transfer the simultaneous
preprocessor obstruction without assuming that all allocated names occur. -/

namespace PhysicalPnp.ClauseEvenPadBarriers

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open SpectralRawFormula (pack)
open ClauseLocalBlocks (packedNames)
open ClausePureRepair (occurs occurs_relabel)
open ClauseLinearFold (degree)

private def tally [DecidableEq α] (F : CNF α) (i : α) := (F.map (fun c=>(c.map Prod.fst).count i)).sum

private theorem tally_map [DecidableEq α] [DecidableEq β] (F : CNF α) (e : α ↪ β) (i : α) :
    tally (F.relabel e) (e i)=tally F i := by
  have row (c : CNF.Clause α) : ((c.relabel e).map Prod.fst).count (e i)=(c.map Prod.fst).count i := by
    have mapped : (c.relabel e).map Prod.fst=(c.map Prod.fst).map e := by
      simp [CNF.Clause.relabel,List.map_map,Function.comp_def]
    rw [mapped,List.count_map_of_injective _ _ e.injective]
  simp [tally,CNF.relabel,List.map_map,Function.comp_def,row]

/-- Names erased by the occurrence packer never introduce a new observed site. -/
theorem packed_source (F : Formula n) (e : Fin n ↪ ℕ) (j : Fin (pack (F.relabel e)).names.length) :
    ∃i : Fin n, degree (pack (F.relabel e)).formula j=degree F i ∧
      ∀b,occurs (pack (F.relabel e)).formula j b=occurs F i b := by
  let R := F.relabel e
  let p := pack R
  let addr := packedNames R
  have present : addr j∈(SpectralRawFormula.occurrences R).dedup := List.get_mem p.names j
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp (List.mem_dedup.mp present)
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,hl,hname⟩ := List.mem_map.mp hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
  have back : e u.1=addr j := hname
  have restored : p.formula.relabel addr=F.relabel e := SpectralRawFormula.restore R
  refine ⟨u.1,?_,?_⟩
  · change tally p.formula j=tally F u.1
    rw [←tally_map p.formula addr j,restored,←back,tally_map]
  · intro b
    change occurs p.formula j b=occurs F u.1 b
    rw [←occurs_relabel addr p.formula j b,restored,←back,occurs_relabel]

def Stalled (F : Formula n) : Prop :=
  ClausePureRepair.residual F=F ∧ ClauseQuotientCoverSearch.contract F=F ∧ (ClauseLinearFold.preprocess F).result=F

/-- Applies to every binary spelling of the given signed rows under an
injective numerical naming, including spellings with sparse names. -/
theorem parsed_stall (F : Formula n) (e : Fin n ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some (F.relabel e))
    (shape : ClauseLinearProbe.Proper F ∧ ClauseLinearProbe.Linear F)
    (mixed : Mixed F) (even : ∀i,Even (degree F i)) :
    ∃p,SpectralRawFormula.parse w=some p ∧ Stalled p.formula := by
  let R := F.relabel e
  have sh := (ClauseLinearProbe.packed_shape R).mpr ((ClauseLinearProbe.shape_rename e F).mpr shape)
  refine ⟨pack R,by simp [SpectralRawFormula.parse,spelling,R],unchanged _ sh.1 sh.2 ?_ ?_⟩
  · intro j
    obtain ⟨i,_,h⟩ := packed_source F e j
    exact (h false).trans ((mixed i).trans (h true).symm)
  · intro j
    obtain ⟨i,h,_⟩ := packed_source F e j
    exact h ▸ even i

theorem pad_mixed (F : Formula n) : Mixed (ClauseEvenPad.formula F) := by
  intro i
  apply Bool.eq_iff_iff.mpr
  simpa only [ClausePureRepair.occurs_iff] using ClauseEvenPad.mixed_iff F i

theorem padded_spelling (F : Formula n) (proper : ClauseLinearProbe.Proper F) (linear : ClauseLinearProbe.Linear F)
    (e : Fin (ClauseEvenPad.sites n) ↪ ℕ) (w : Word)
    (spelling : HistoryCNF.parse w=some ((ClauseEvenPad.formula F).relabel e)) :
    ∃p,SpectralRawFormula.parse w=some p ∧ Stalled p.formula :=
  parsed_stall _ e w spelling ⟨ClauseEvenPad.proper _ proper,ClauseEvenPad.linear _ linear⟩
    (pad_mixed _) (ClauseEvenPad.even_degree _)

end PhysicalPnp.ClauseEvenPadBarriers
