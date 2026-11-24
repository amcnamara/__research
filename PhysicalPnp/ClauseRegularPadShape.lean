import PhysicalPnp.ClauseRegularPad

/-! Private sites of different nine-point blocks are disjoint. An original
row can meet a block only at its host. -/
namespace PhysicalPnp.ClauseRegularPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear OverlapOne names)
open private map_names map_proper map_linear from PhysicalPnp.ClauseEvenPadShape

theorem proper (F : Formula n) (h : Proper F) : Proper (formula F) := by
  intro c hc
  rcases List.mem_append.mp hc with old|added
  · exact map_proper (data n) F h c old
  · obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp added
    exact map_proper (mount i) _ local_proper c inside

private theorem mounted_name (i : Fin n) (c : CNF.Clause (Fin (sites n))) (hc : c∈mounted i)
    (v : Fin (sites n)) (hv : v∈names c) : ∃j,mount i j=v := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
  rw [map_names] at hv
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hv
  exact ⟨j,eq⟩

private theorem between (i k : Fin n) (ne : i≠k) (c d) (hc : c∈mounted i) (hd : d∈mounted k) : OverlapOne c d := by
  intro u uc ud
  obtain ⟨j,rfl⟩ := mounted_name i c hc u uc
  obtain ⟨z,eq⟩ := mounted_name k d hd _ ud
  exact (ne ((mount_eq ..).mp eq.symm).1).elim

private theorem old_new (i : Fin n) (c : CNF.Clause (Fin n)) (d) (hd : d∈mounted i) :
    OverlapOne (c.relabel (data n)) d := by
  have only (u : Fin (sites n)) (uc : u∈names (c.relabel (data n))) (ud : u∈names d) : u=data n i := by
    rw [map_names] at uc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp uc
    obtain ⟨j,eq⟩ := mounted_name i d hd _ ud
    exact congrArg (data n) ((mount_eq ..).mp eq.symm).1
  intro u uc ud v vc vd
  exact (only v vc vd).trans (only u uc ud).symm

theorem linear (F : Formula n) (h : Linear F) : Linear (formula F) := by
  apply List.pairwise_append.mpr
  refine ⟨map_linear (data n) F h,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    exact ⟨fun i _=>map_linear (mount i) _ local_linear,
      (List.nodup_finRange n).imp (fun {i k} ne c hc d hd=>between i k ne c d hc hd)⟩
  · intro c hc d hd
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp hd
    exact old_new i r d inside

theorem proper_linear (F : Formula n) (p : Proper F) (l : Linear F) :
    Proper (formula F) ∧ Linear (formula F) := ⟨proper F p,linear F l⟩

end PhysicalPnp.ClauseRegularPad
