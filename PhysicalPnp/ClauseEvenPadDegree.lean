import PhysicalPnp.ClauseEvenPadShape

/-! The optional third port makes every original occurrence count even.
Every allocated private name occurs exactly twice at opposite signs when its
copy is active, and zero times otherwise. -/
namespace PhysicalPnp.ClauseEvenPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearFold (degree degree_append countRow)

private theorem mapped_names (f : Fin n→Fin d) (c : CNF.Clause (Fin n)) :
    (c.relabel f).map Prod.fst=(c.map Prod.fst).map f := by
  simp [CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem degree_map (F : Formula n) (f : Fin n ↪ Fin d) (i : Fin n) :
    degree (F.relabel f) (f i)=degree F i := by
  have same (c : CNF.Clause (Fin n)) :
      countRow (f i) (c.relabel f)=countRow i c := by
    rw [countRow,mapped_names,List.count_map_of_injective _ _ f.injective]
    rfl
  simp [degree,CNF.relabel,List.map_map,Function.comp_def,same]

private theorem degree_away (F : Formula n) (f : Fin n ↪ Fin d) (i : Fin d) (h : ∀j,f j≠i) :
    degree (F.relabel f) i=0 := by
  have empty (c : CNF.Clause (Fin n)) : countRow i (c.relabel f)=0 := by
    rw [countRow,mapped_names,List.count_eq_zero]
    rintro hit
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
    exact h j eq
  simp [degree,CNF.relabel,List.map_map,Function.comp_def,empty,List.map_const']

theorem mounted_data (k : Key n) (i : Fin n) :
    degree (mounted k) (data n i)=if k.1=i then 1 else 0 := by
  by_cases eq : k.1=i
  · rw [←eq,if_pos rfl,←mount_port]
    exact (degree_map _ _ _).trans (block_port _).1
  · rw [if_neg eq]
    apply degree_away
    intro j
    induction j using Fin.cases
    · exact fun hit=>eq ((data n).injective hit)
    · exact fun h=>disjoint_site i k _ h.symm

theorem mounted_private (k l : Key n) (j : Fin 7) :
    degree (mounted l) (privateSite k j)=if l=k then 2 else 0 := by
  by_cases eq : l=k
  · subst l
    rw [if_pos rfl,←mount_edge]
    exact (degree_map _ _ _).trans (block_edge _ _).1
  · rw [if_neg eq]
    apply degree_away
    intro i
    induction i using Fin.cases
    · exact disjoint_site l.1 k j
    · exact fun hit=>eq ((private_inj ..).mp hit).1

private theorem extra (F : Formula n) (i : Fin (sites n)) :
    degree ((keys F).flatMap mounted) i=∑k : Key n,if active F k then degree (mounted k) i else 0 := by
  have count (xs : List (Key n)) :
      degree ((xs.filter (active F)).flatMap mounted) i=
      (xs.map (fun k=>if active F k then degree (mounted k) i else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      cases h : active F k <;> simp [h,List.filter_cons,degree_append,ih]
  rw [keys,count,allKeys,List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp (finProdFinEquiv.symm : Fin (n*3) ≃ Key n) (fun k=>if active F k then degree (mounted k) i else 0)

theorem degree_data (F : Formula n) (i : Fin n) :
    degree (formula F) (data n i)=degree F i+2+(degree F i)%2 := by
  rw [formula,degree_append,degree_map,extra,Fintype.sum_prod_type]
  have rowSum (j : Fin n) :
      (∑t : Fin 3,if active F (j,t) then degree (mounted (j,t)) (data n i) else 0)=
      if j=i then 2+(degree F i)%2 else 0 := by
    by_cases eq : j=i
    · subst j
      cases h : degree F i%2 with
      | zero => simp [mounted_data,active,Fin.sum_univ_three,h]
      | succ a =>
        have small := Nat.mod_lt (degree F i) (by decide : 0<2)
        obtain rfl : a=0 := by omega
        simp [mounted_data,active,Fin.sum_univ_three,h]
    · simp [mounted_data,eq]
  simp_rw [rowSum]
  simp [Nat.add_assoc]

theorem degree_private (F : Formula n) (k : Key n) (j : Fin 7) :
    degree (formula F) (privateSite k j)=if active F k then 2 else 0 := by
  rw [formula,degree_append,degree_away _ _ _ (fun i=>disjoint_site i k j),Nat.zero_add,extra]
  calc
    _=∑l : Key n,if l=k then (if active F k then 2 else 0 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases eq : l=k <;> simp [mounted_private,eq]
    _=_ := by simp

theorem even_degree (F : Formula n) (i : Fin (sites n)) : Even (degree (formula F) i) := by
  obtain ⟨t,rfl⟩ := (index n).surjective i
  rcases t with i|⟨k,j⟩
  · change Even (degree (formula F) (data n i))
    rw [degree_data,even_iff_two_dvd]
    exact ⟨degree F i/2+1+degree F i%2,by omega⟩
  · change Even (degree (formula F) (privateSite k j))
    rw [degree_private]
    split <;> decide

private theorem carries (F : Formula n) (k : Key n) (on_ : k∈keys F) (i : Fin 8) (b : Bool)
    (occ : ∃c∈block (sign k.2),(i,b)∈c) : ∃c∈formula F,(mount k i,b)∈c := by
  obtain ⟨c,mc,mem⟩ := occ
  refine ⟨c.relabel (mount k),List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,on_,List.mem_map_of_mem mc⟩),?_⟩
  exact List.mem_map_of_mem (f:=fun p=>(mount k p.1,p.2)) mem

theorem mixed_data (F : Formula n) (i : Fin n) (b : Bool) : ∃c∈formula F,(data n i,b)∈c := by
  cases b with
  | false => exact carries F (i,1) ((mem_keys ..).mpr (by simp [active])) 0 false (block_port false).2
  | true => exact carries F (i,0) ((mem_keys ..).mpr (by simp [active])) 0 true (block_port true).2

theorem mixed_private (F : Formula n) (k : Key n) (j : Fin 7) (on_ : k∈keys F) (b : Bool) :
    ∃c∈formula F,(privateSite k j,b)∈c := carries F k on_ j.succ b ((block_edge _ j).2 b)

theorem mixed (F : Formula n) (i : Fin (sites n)) (used : 0<degree (formula F) i) (b : Bool) :
    ∃c∈formula F,(i,b)∈c := by
  obtain ⟨t,rfl⟩ := (index n).surjective i
  rcases t with v|⟨k,j⟩
  · exact mixed_data F v b
  · change 0<degree (formula F) (privateSite k j) at used
    rw [degree_private] at used
    split at used
    · rename_i activeKey
      exact mixed_private F k j ((mem_keys ..).mpr activeKey) b
    · omega

theorem degree_pos (G : Formula n) (i : Fin n) (b : Bool) (h : ∃c∈G,(i,b)∈c) : 0<degree G i := by
  induction G with
  | nil => simp at h
  | cons c G ih =>
    change 0<countRow i c+degree G i
    obtain ⟨d,mem,lit⟩ := h
    rcases List.mem_cons.mp mem with rfl|tail
    · have pos : 0<countRow i d := List.count_pos_iff.mpr (List.mem_map_of_mem (f:=Prod.fst) lit)
      omega
    · have pos := ih ⟨d,tail,lit⟩
      omega

theorem mixed_iff (F : Formula n) (i : Fin (sites n)) :
    (∃c∈formula F,(i,false)∈c) ↔ ∃c∈formula F,(i,true)∈c :=
  ⟨fun h=>mixed F i (degree_pos _ i false h) true,fun h=>mixed F i (degree_pos _ i true h) false⟩

end PhysicalPnp.ClauseEvenPad
