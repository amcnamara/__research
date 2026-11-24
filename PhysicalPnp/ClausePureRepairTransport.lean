import PhysicalPnp.ClausePureRepair
import PhysicalPnp.ClauseCoverSearchFamily

/-! The residual is invariant under changes of names and under permutations
of the clauses and their literals. This includes the parser's dense names. -/
namespace PhysicalPnp.ClausePureRepair

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (Presentation)

theorem residual_eq (F : Formula n) : residual F=prune (pin F) F := by rw [residual,table_get]

theorem occurs_relabel [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) (i : α) (b : Bool) :
    occurs (F.relabel e) (e i) b=occurs F i b := by
  apply Bool.eq_iff_iff.mpr
  rw [occurs_iff,occurs_iff]
  constructor
  · rintro ⟨c,hc,hl⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨j,v⟩,hj,eq⟩ := List.mem_map.mp hl
    obtain ⟨same,rfl⟩ := Prod.mk.inj eq
    obtain rfl := e.injective same
    exact ⟨d,hd,hj⟩
  · rintro ⟨d,hd,hl⟩
    exact ⟨d.relabel e,List.mem_map_of_mem hd,List.mem_map_of_mem (f:=Prod.map e id) hl⟩

theorem pin_relabel [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) (i : α) :
    pin (F.relabel e) (e i)=pin F i := by simp [pin,occurs_relabel]

theorem prune_relabel [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) :
    prune (pin (F.relabel e)) (F.relabel e)=(prune (pin F) F).relabel e := by
  have pick (c : CNF.Clause α) : discharged (pin (F.relabel e)) (c.relabel e)=discharged (pin F) c := by
    simp [discharged,CNF.Clause.relabel,List.any_map,Function.comp_def,pin_relabel]
  change (F.map (CNF.Clause.relabel e)).filter _ = List.map (CNF.Clause.relabel e) (F.filter _)
  simp only [List.filter_map,Function.comp_def,pick]

private theorem inner_occurs [DecidableEq α] {F G : CNF α} (rows : List.Forall₂ List.Perm F G) (i : α) (b : Bool) :
    occurs F i b=occurs G i b := by
  induction rows with
  | nil => rfl
  | @cons c d _ _ row _ ih =>
    have same : c.contains (i,b)=d.contains (i,b) := by
      apply Bool.eq_iff_iff.mpr
      simpa using row.mem_iff (a:=(i,b))
    simpa only [occurs,List.any_cons,same] using congrArg (fun s => d.contains (i,b) || s) ih

private theorem filtered_rows [DecidableEq α] (ps : α→Option Bool) {F G : CNF α}
    (h : List.Forall₂ List.Perm F G) : List.Forall₂ List.Perm (prune ps F) (prune ps G) := by
  induction h with
  | nil => exact .nil
  | @cons c d _ _ row _ ih =>
    have same : discharged ps c=discharged ps d := by
      apply Bool.eq_iff_iff.mpr
      rw [discharged_iff,discharged_iff]
      exact exists_congr (fun l => and_congr_left (fun _ => row.mem_iff))
    cases keep : discharged ps d
    · simpa [prune,same,keep] using List.Forall₂.cons row ih
    · simpa [prune,same,keep] using ih

theorem presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G) :
    Presentation e (residual F) (residual G) := by
  obtain ⟨H,outer,inner⟩ := p
  have outerPins : pin (F.relabel e)=pin H := by
    funext i
    have both (b : Bool) : occurs (F.relabel e) i b=occurs H i b := by
      apply Bool.eq_iff_iff.mpr
      rw [occurs_iff,occurs_iff]
      exact exists_congr (fun c => and_congr_left (fun _ => outer.mem_iff))
    simp [pin,both]
  have innerPins : pin H=pin G := by funext i; simp [pin,inner_occurs inner]
  rw [residual_eq,residual_eq]
  refine ⟨prune (pin H) H,?_,?_⟩
  · change ((prune (pin F) F).relabel e.toEmbedding).Perm _
    rw [← prune_relabel]
    change (prune (pin (F.relabel e)) (F.relabel e)).Perm _
    rw [outerPins]
    exact outer.filter _
  · rw [innerPins]
    exact filtered_rows _ inner

end PhysicalPnp.ClausePureRepair
