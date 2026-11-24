import PhysicalPnp.ClausePureRepair
import PhysicalPnp.ClauseCoverSearchOrderFamily

/-! Every private filler bit is positive. Both signs of each shared cube
bit occur even on the program with the one missing cube vertex. The sweep
therefore removes all fillers and retains precisely the eight core rows. -/
namespace PhysicalPnp.ClausePureRepair

open Std.Sat (CNF)
open ClauseCoverSearchOrder (siteCount place triple fillers core)

private theorem cube_occurs : ∀ (spare : Bool) (j : Fin 3) (b : Bool),
    occurs (ClauseOverlapCube.formula spare) j b=true := by decide

theorem core_pin (k : ℕ) (spare : Bool) (j : Fin 3) :
    pin (ClauseCoverSearchOrder.formula k spare) (place 0 j)=none := by
  have both (b : Bool) : occurs (ClauseCoverSearchOrder.formula k spare) (place 0 j) b=true := by
    obtain ⟨c,hc,present⟩ := (occurs_iff ..).mp (cube_occurs spare j b)
    apply (occurs_iff ..).mpr
    refine ⟨c.relabel (place 0),List.mem_append_right _ (List.mem_map_of_mem hc),?_⟩
    exact List.mem_map_of_mem (f:=Prod.map (place 0) id) present
  simp [pin,both,choose]

theorem filler_pin (k : ℕ) (spare : Bool) (i : Fin k) (j : Fin 3) :
    pin (ClauseCoverSearchOrder.formula k spare) (place i.succ j)=some true := by
  apply (pin_some ..).mpr
  constructor
  · apply (occurs_iff ..).mpr
    exact ⟨triple i.succ,List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)),
      List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  · apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨c,hc,lit⟩ := (occurs_iff ..).mp present
    rcases List.mem_append.mp hc with f|d
    · obtain ⟨h,_,rfl⟩ := List.mem_map.mp f
      obtain ⟨t,eq⟩ := List.mem_ofFn.mp lit
      exact Bool.noConfusion (congrArg Prod.snd eq)
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp d
      obtain ⟨l,_,eq⟩ := List.mem_map.mp lit
      have clash : place (0 : Fin (k+1)) l.1=place i.succ j := congrArg Prod.fst eq
      exact Fin.succ_ne_zero i (ClauseCoverSearchOrder.place_eq clash).1.symm

theorem family_residual (k : ℕ) (spare : Bool) :
    residual (ClauseCoverSearchOrder.formula k spare)=core k spare := by
  rw [residual,table_get]
  let ps := pin (ClauseCoverSearchOrder.formula k spare)
  change ((fillers k ++ core k spare).filter (fun c => !discharged ps c))=_
  rw [List.filter_append]
  have gone : (fillers k).filter (fun c => !discharged ps c)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    have lit : discharged ps (triple i.succ)=true := (discharged_iff ..).mpr
      ⟨(place i.succ 0,true),List.mem_ofFn.mpr ⟨0,rfl⟩,filler_pin k spare i 0⟩
    simp [lit]
  rw [gone,List.nil_append]
  apply List.filter_eq_self.mpr
  intro c hc
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  cases hit : discharged ps (d.relabel (place (0 : Fin (k+1)))) with
  | false => rfl
  | true =>
    obtain ⟨l,hl,m⟩ := (discharged_iff ..).mp hit
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    have eq := core_pin k spare v.1
    change pin (ClauseCoverSearchOrder.formula k spare) (place 0 v.1)=some v.2 at m
    simp [eq] at m

theorem family_cover (k : ℕ) (spare : Bool) :
    ClauseCoverSearch.Covers {place (0 : Fin (k+1)) 0} (residual (ClauseCoverSearchOrder.formula k spare)) := by
  rw [family_residual]
  intro c hc
  have mem := List.mem_map_of_mem (f:=List.map Prod.fst) hc
  rw [ClauseCoverSearchOrder.core_shape] at mem
  have same := (List.mem_replicate.mp mem).2
  have count := congrArg (fun xs => (xs.filter (fun i => decide (i≠place (0 : Fin (k+1)) 0))).length) same
  simp only [List.filter_map,List.length_map,Function.comp_def] at count
  simpa [Finset.mem_singleton, (place (0 : Fin (k+1))).injective.eq_iff] using count.le

theorem family (k : ℕ) (spare : Bool) : (run 1 (ClauseCoverSearchOrder.formula k spare)).isSome=spare := by
  apply Bool.eq_iff_iff.mpr
  exact (on_cover 1 _ _ (by simp) (family_cover k spare)).trans (ClauseCoverSearchOrder.family_models k spare)

end PhysicalPnp.ClausePureRepair
