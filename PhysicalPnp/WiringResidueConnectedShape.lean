import PhysicalPnp.WiringResidueShape
import PhysicalPnp.WiringResidueConnected

/-! The joined family retains degrees two and three, and its full variable
incidence graph is connected. Address contributions are matched term for
term in the total length of the ordinary raw SAT files. -/
namespace PhysicalPnp.WiringResidue.Connected

open SharingCircle (Triple)

def localRows (b : Bool) : Wiring (Fin 13) :=
  (base b).map (move old) ++ [⟨10,11,12⟩,⟨9,11,12⟩,⟨9,10,12⟩,
    ⟨old 4,7,9⟩,⟨7,8,10⟩]

def crossing (i : Fin k) : Triple (Fin k×Fin 13) := ⟨(i,7),(i,8),(finRotate k i,11)⟩

theorem split_stage (b : Bool) (i : Fin k) : stage b i=(localRows b).map (move (Prod.mk i))++[crossing i] := by
  cases b <;> rfl

private def prefixSites (b : Bool) := ports (localRows b)++[7,8]

private theorem stage_ports (b : Bool) (i : Fin k) :
    ports (stage b i)=(prefixSites b).map (Prod.mk i)++[(finRotate k i,11)] := by
  rw [split_stage]
  simp only [ports,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (ports ((localRows b).map (move (Prod.mk i)))) ++ (crossing i).sites=_
  simp [prefixSites,moved_ports,crossing,Triple.sites]

local instance (priority := high) (k : ℕ) : BEq (Fin k×Fin 13) := instBEqOfDecidableEq

private theorem sameBlock {i j : Fin k} (us : List (Fin 13)) (v : Fin 13) :
    (us.map (Prod.mk j)).count (i,v)=if j=i then us.count v else 0 := by
  by_cases e:j=i
  · subst i;rw [if_pos rfl];exact List.count_map_of_injective us (Prod.mk j) (fun _ _ h=>congrArg Prod.snd h) v
  · rw [if_neg e,List.count_eq_zero]
    rintro mem
    obtain ⟨u,_,eq⟩:=List.mem_map.mp mem
    exact e (congrArg Prod.fst eq)

private theorem routed (j i : Fin k) (v : Fin 13) (b : Bool) :
    hits (stage b j) (i,v)=(if j=i then (prefixSites b).count v else 0)+
      (if j=(finRotate k).symm i then (if v=11 then 1 else 0) else 0) := by
  change (ports _).count _=_
  rw [stage_ports,List.count_append,sameBlock]
  congr 1
  by_cases same:j=(finRotate k).symm i
  · subst j
    simp only [Equiv.apply_symm_apply,if_pos rfl,List.count_singleton,beq_iff_eq,Prod.mk.injEq,true_and]
    by_cases same:v=11 <;> simp_all
    exact Ne.symm same
  · have apart : finRotate k j≠i:=fun h=>same ((finRotate k).eq_symm_apply.mpr h)
    simp [same,apart,Prod.ext_iff,List.count_singleton]

private theorem localDegrees : ∀(b : Bool) (v : Fin 13),
    (prefixSites b).count v + (if v=11 then 1 else 0) =
      if v=5 ∨ v=6 ∨ v=8 then 2 else 3 := by decide +kernel

theorem degree (k : ℕ) (b : Bool) (i : Fin k) (v : Fin 13) :
    hits (wiring k b) (i,v)=if v=5 ∨ v=6 ∨ v=8 then 2 else 3 := by
  simp only [wiring,all_hits,routed,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact localDegrees b v

theorem length (k : ℕ) (b : Bool) : (wiring k b).length=k*12 :=
  all_length _ 12 (fun i=>by cases b <;> rfl)

theorem matched (k : ℕ) : (word k true).length=(word k false).length :=
  same_size _ _ (by rw [length,length]) (fun ⟨i,v⟩=>by rw [degree,degree])

theorem bits (k : ℕ) (b : Bool) : (word k b).length≤1+(26*k+3)*(156*k) := by
  convert bits_polynomial (wiring k b) using 1
  rw [length]
  ring

private theorem local_proper : ∀(b : Bool), ((localRows b).all (fun t=>decide t.sites.Nodup))=true := by decide +kernel

private theorem mount_sites (t : Triple V) (f : V→T) : (move f t).sites=t.sites.map f := rfl

theorem proper (t : Triple (Fin k×Fin 13)) (mem : t∈wiring k b) : t.sites.Nodup := by
  obtain ⟨i,_,at_i⟩:=List.mem_flatMap.mp mem
  rw [split_stage] at at_i
  rcases List.mem_append.mp at_i with left|right
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp left
    rw [mount_sites]
    exact (of_decide_eq_true (List.all_eq_true.mp (local_proper b) r hr)).map (fun _ _ e=>congrArg Prod.snd e)
  · obtain rfl:=List.mem_singleton.mp right
    simp [crossing,Triple.sites,Prod.ext_iff]

def Adj (W : Wiring V) (u v : V) := ∃t∈W,u∈t.sites ∧ v∈t.sites
abbrev Path (W : Wiring V) := Relation.ReflTransGen (Adj W)

private theorem reverse {u v : V} (path : Path W u v) : Path W v u := by
  induction path with
  | refl=>exact .refl
  | tail _ step ih=>obtain ⟨t,ht,hu,hv⟩:=step;exact (Relation.ReflTransGen.single ⟨t,ht,hv,hu⟩).trans ih

private def near (b : Bool) (i j : Fin 13) : Bool :=
  (localRows b).any fun t=>t.sites.contains i && t.sites.contains j

set_option maxRecDepth 8192 in
private theorem two_hops : ∀(b : Bool) (v : Fin 13),∃m : Fin 13,near b (old 4) m=true ∧ near b m v=true := by
  decide +kernel

private theorem contains_stage (i : Fin k) (h : t∈stage b i) : t∈wiring k b :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩

private theorem in_block (i : Fin k) (q : near b u v=true) : Adj (wiring k b) (i,u) (i,v) := by
  obtain ⟨t,ht,h⟩:=List.any_eq_true.mp q
  simp only [Bool.and_eq_true] at h
  obtain ⟨hu,hv⟩:=h
  refine ⟨move (Prod.mk i) t,contains_stage i ?_,?_,?_⟩
  · rw [split_stage]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · rw [mount_sites];exact List.mem_map.mpr ⟨u,List.contains_iff_mem.mp hu,rfl⟩
  · rw [mount_sites];exact List.mem_map.mpr ⟨v,List.contains_iff_mem.mp hv,rfl⟩

private theorem local_path (i : Fin k) (v : Fin 13) : Path (wiring k b) (i,old 4) (i,v) := by
  obtain ⟨m,p,q⟩:=two_hops b v
  exact (Relation.ReflTransGen.single (in_block i p)).tail (in_block i q)

private theorem bridge (i : Fin k) : Path (wiring k b) (i,old 4) (finRotate k i,old 4) := by
  apply (local_path i 7).trans
  apply (Relation.ReflTransGen.single (b:=(finRotate k i,11)) ?_).trans (reverse (local_path _ 11))
  refine ⟨crossing i,contains_stage i ?_,by simp [crossing,Triple.sites],by simp [crossing,Triple.sites]⟩
  rw [split_stage];simp

theorem connected (b : Bool) (u v : Fin k×Fin 13) : Path (wiring k b) u v := by
  cases k with
  | zero=>exact u.1.elim0
  | succ k=>
    have walk (i : Fin (k+1)) : Path (wiring (k+1) b) (0,old 4) (i,old 4) := by
      induction i using Fin.induction with
      | zero=>exact .refl
      | succ i ih=>
        have next : finRotate (k+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
        exact ih.trans (next ▸ bridge (b:=b) i.castSucc)
    exact (((reverse (local_path u.1 u.2)).trans (reverse (walk u.1))).trans (walk v.1)).trans (local_path v.1 v.2)

end PhysicalPnp.WiringResidue.Connected
