import PhysicalPnp.ClauseEvenPad

/-! Mounts share at most their external host, and each pad row meets the
original formula only at that host. This preserves linearity independently
of the original occurrence degrees and of the input polarity pattern. -/
namespace PhysicalPnp.ClauseEvenPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear OverlapOne names)

private theorem map_names {α β : Type*} (f : α→β) (c : CNF.Clause α) :
    names (c.relabel f)=(names c).map f := by
  simp [names,CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem map_proper {α β : Type*} (f : α ↪ β) (F : CNF α) (h : Proper F) : Proper (F.relabel f) := by
  intro c hc
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp hc
  rw [map_names]
  exact ⟨(h d md).1.map f.injective,by simpa [CNF.Clause.relabel] using (h d md).2⟩

private theorem map_linear {α β : Type*} (f : α ↪ β) (F : CNF α) (h : Linear F) : Linear (F.relabel f) := by
  apply List.pairwise_map.mpr
  apply h.imp
  intro a b pair i ia ib j ja jb
  rw [map_names] at ia ib ja jb
  obtain ⟨r,ra,rfl⟩ := List.mem_map.mp ia
  obtain ⟨t,ta,rfl⟩ := List.mem_map.mp ja
  exact congrArg f (pair r ra (by simpa using ib) t ta (by simpa using jb))

theorem proper (F : Formula n) (h : Proper F) : Proper (formula F) := by
  intro c mem
  rcases List.mem_append.mp mem with left|right
  · exact map_proper (data n) F h c left
  · obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp right
    exact map_proper (mount k) _ (block_proper _) c mk

private theorem inside (k : Key n) (c) (mem : c∈mounted k) (v : Fin (sites n)) (site : v∈names c) :
    v=data n k.1 ∨ ∃j,v=privateSite k j := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
  rw [map_names] at site
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp site
  induction i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨j,rfl⟩

private theorem separate (k l : Key n) (diff : k≠l) (c d) (mc : c∈mounted k) (md : d∈mounted l) : OverlapOne c d := by
  have external (i) (ic : i∈names c) (id : i∈names d) : i=data n k.1 := by
    rcases inside k c mc i ic with port|⟨p,rfl⟩
    · exact port
    rcases inside l d md _ id with port|⟨q,eq⟩
    · exact (disjoint_site _ _ _ port.symm).elim
    · exact (diff ((private_inj ..).mp eq).1).elim
  intro a ac ad b bc bd
  exact (external b bc bd).trans (external a ac ad).symm

private theorem outside (k : Key n) (c : CNF.Clause (Fin n)) (d) (md : d∈mounted k) :
    OverlapOne (c.relabel (data n)) d := by
  have external (i) (ic : i∈names (c.relabel (data n))) (id : i∈names d) : i=data n k.1 := by
    rcases inside k d md i id with port|⟨p,rfl⟩
    · exact port
    rw [map_names] at ic
    obtain ⟨q,_,eq⟩ := List.mem_map.mp ic
    exact (disjoint_site _ _ _ eq).elim
  intro a ac ad b bc bd
  exact (external b bc bd).trans (external a ac ad).symm

theorem linear (F : Formula n) (h : Linear F) : Linear (formula F) := by
  apply List.pairwise_append.mpr
  refine ⟨map_linear (data n) F h,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    exact ⟨fun k _=>map_linear (mount k) _ (block_linear _),
      (keys_nodup F).imp (fun {k l} ne c mc d md=>separate k l ne c d mc md)⟩
  · intro c mc d md
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mc
    obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp md
    exact outside k a d mk

theorem proper_linear (F : Formula n) (p : Proper F) (l : Linear F) :
    Proper (formula F) ∧ Linear (formula F) := ⟨proper F p,linear F l⟩

end PhysicalPnp.ClauseEvenPad
