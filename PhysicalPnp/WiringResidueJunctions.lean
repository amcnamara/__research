import PhysicalPnp.WiringResidueConnectedShape

/-! Distinct physical row positions of the connected positive exact-one
family carry distinct unordered triples, including at circumference one. -/
namespace PhysicalPnp.WiringResidue.Connected

open SharingCircle (Triple)

def footprint [DecidableEq V] (t : Triple V) : Finset V := t.sites.toFinset

private theorem local_keys : ∀b : Bool,((localRows b++[(⟨7,8,11⟩ : Triple (Fin 13))]).map footprint).Nodup := by
  decide +kernel

private def tags (s : Finset (Fin k×Fin 13)) : Finset (Fin 13) := s.image Prod.snd

private theorem stage_keys (b : Bool) (i : Fin k) : ((stage b i).map footprint).Nodup := by
  have mounted (t : Triple (Fin 13)) : tags (footprint (move (Prod.mk i) t))=footprint t := by
    simp [tags,footprint,move,Triple.sites]
  have cross : tags (footprint (crossing i))=footprint (⟨7,8,11⟩ : Triple (Fin 13)) := by
    simp [tags,footprint,crossing,Triple.sites]
  apply List.Nodup.of_map tags
  simpa only [split_stage,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    mounted,cross] using local_keys b

private theorem home (t : Triple (Fin k×Fin 13)) (mem : t∈stage b i) :
    t.a.1=i ∧ t.b.1=i := by
  rw [split_stage] at mem
  rcases List.mem_append.mp mem with here|remote
  · obtain ⟨r,_,rfl⟩:=List.mem_map.mp here
    exact ⟨rfl,rfl⟩
  · obtain rfl:=List.mem_singleton.mp remote
    exact ⟨rfl,rfl⟩

private theorem only_third (t : Triple (Fin k×Fin 13)) (h : t∈stage b i) (x : Fin k×Fin 13)
    (mem : x∈footprint t) (outside : x.1≠i) : x=t.c := by
  change x∈t.sites.toFinset at mem
  rw [List.mem_toFinset,Triple.sites] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (outside (home t h).1).elim
  · exact (outside (home t h).2).elim
  · rfl

private theorem apart (b : Bool) {i j : Fin k} (ij : i≠j) :
    (List.map footprint (stage b i)).Disjoint (List.map footprint (stage b j)) := by
  intro s left right
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp left
  obtain ⟨r,hr,same⟩:=List.mem_map.mp right
  have a : t.a=r.c := only_third r hr t.a (by rw [same];simp [footprint,Triple.sites])
    (by rwa [(home t ht).1])
  have c : t.b=r.c := only_third r hr t.b (by rw [same];simp [footprint,Triple.sites])
    (by rwa [(home t ht).2])
  have prop := proper t (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,ht⟩)
  exact (List.nodup_cons.mp prop).1 (List.mem_cons.mpr (.inl (a.trans c.symm)))

theorem junctions_distinct (k : ℕ) (b : Bool) : ((wiring k b).map footprint).Nodup := by
  rw [wiring,List.map_flatMap,List.nodup_flatMap]
  exact ⟨fun i _=>stage_keys b i,(List.nodup_finRange k).imp (fun h=>apart b h)⟩

end PhysicalPnp.WiringResidue.Connected
