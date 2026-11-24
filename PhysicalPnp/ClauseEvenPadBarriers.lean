import PhysicalPnp.ClausePureRepairWork
import PhysicalPnp.ClauseQuotientCoverLinear
import PhysicalPnp.ClauseLinearFoldRepair
import PhysicalPnp.ClauseLinearFoldRigidity
import PhysicalPnp.ClauseLinearFoldInverseCNF

/-! Combine the exact hypotheses under which three signed preprocessors
return their original input. The simultaneous inverse is a decoder with
a compiler promise; outside that promise it can merge every row. -/

namespace PhysicalPnp.ClauseEvenPadBarriers

open LocalReferenceSpin (Formula)
open ClauseLinearFold (degree discover preprocess mask)
open ClausePureRepair (occurs)
open Std.Sat (CNF)

def Mixed (F : Formula n) := ∀i,occurs F i false=occurs F i true

theorem no_pin (F : Formula n) (mixed : Mixed F) (i : Fin n) : ClausePureRepair.pin F i=none := by
  rw [ClausePureRepair.pin,mixed i]
  cases occurs F i true <;> rfl

theorem pure_same (F : Formula n) (mixed : Mixed F) : ClausePureRepair.residual F=F := by
  rw [ClausePureRepair.residual,ClausePureRepair.table_get,ClausePureRepair.prune]
  apply List.filter_eq_self.mpr
  intro c _
  simp [ClausePureRepair.discharged,no_pin F mixed]

theorem no_fold (F : Formula n) (counts : ∀i,degree F i≠3) : discover F=none := by
  cases h : discover F with
  | none=>rfl
  | some p=>exact False.elim (counts (p.hidden 0) (ClauseLinearFold.valid_private_degree F p (ClauseLinearFold.found h) 0))

theorem fold_same (F : Formula n) (counts : ∀i,degree F i≠3) : (preprocess F).result=F := by
  unfold preprocess
  cases F.length/5 <;> simp [ClauseLinearFold.peel,no_fold F counts]

theorem unchanged (F : Formula n) (proper : ClauseLinearProbe.Proper F) (linear : ClauseLinearProbe.Linear F)
    (mixed : Mixed F) (even : ∀i,Even (degree F i)) :
    ClausePureRepair.residual F=F ∧ ClauseQuotientCoverSearch.contract F=F ∧ (preprocess F).result=F := by
  refine ⟨pure_same F mixed,ClauseQuotientCoverSearch.linear_contract F proper linear,fold_same F ?_⟩
  intro i
  obtain ⟨v,h⟩ := even i
  omega

open ClauseLinearFold.Inverse (pieces piece neighborhood tags records gather decode emit)
open private labels_mem from PhysicalPnp.ClauseLinearFoldInverseCNF

private theorem no_mark (F : Formula n) (counts : ∀i,degree F i≠3) :
    (mask F).get=fun _=>false := by
  funext i
  simp [mask,Vector.get,counts i]

private theorem flat_tags (F : Formula n) (counts : ∀i,degree F i≠3) :
    tags F = F.map (fun c=>(∅,c.toFinset)) := by
  simp [tags,pieces,no_mark F counts,piece,neighborhood,List.map_map,Function.comp_def]

/-- If both signs of some site occur, the inverse's single empty private
key gathers a tautological clause, and accepts every assignment. Applying
this particular exact inverse to an arbitrary file requires its promise. -/
theorem inverse_always_true (F : Formula n) (counts : ∀i,degree F i≠3) (i : Fin n)
    (both : ∀b,occurs F i b=true) (x : Fin n→Bool) : (decode F).eval x=true := by
  obtain ⟨c,hc,inRow⟩ := (ClausePureRepair.occurs_iff _ _ _).mp (both (x i))
  let ts := tags F
  have known : (∅,c.toFinset)∈ts := by
    rw [show ts=F.map (fun c=>(∅,c.toFinset)) from flat_tags F counts]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have literal : (i,x i)∈gather ts.toFinset ∅ := by
    apply Finset.mem_biUnion.mpr
    exact ⟨(∅,c.toFinset),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr known,rfl⟩,List.mem_toFinset.mpr inRow⟩
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨key,hk,rfl⟩ := List.mem_map.mp hr
  obtain ⟨kv,kvIn,keyEq⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
  rw [flat_tags F counts] at kvIn
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp kvIn
  subst key
  apply List.any_eq_true.mpr
  exact ⟨(i,x i),List.mem_filter.mpr ⟨labels_mem _,by simpa only [decide_eq_true_eq] using literal⟩,by simp⟩

end PhysicalPnp.ClauseEvenPadBarriers
