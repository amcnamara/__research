import PhysicalPnp.ClauseLinearFoldInverse

/-! In any accepted match the six different private pairs force six distinct
row indices. Its four private names therefore have literal occurrence count
three in the entire original formula. On a presented compiler output the
matched quartet and the external signed literal set are uniquely determined
as a planted block even if several source clauses are identical. -/
namespace PhysicalPnp.ClauseLinearFold

open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source)
open ClauseLinearCover (data aux formula)
open ClauseLinearForcer (port first second)
open ClauseLocalBlocks (Presentation)
open Std.Sat (CNF)
open private local_private from PhysicalPnp.ClauseLinearFoldDegree
open private edge pin pin_block part piece_perm pool_iff all_ports from PhysicalPnp.ClauseLinearFoldInverse

private def rowAt (p : Pattern n) (j : Fin 6) : Clause n := (ClauseLinearForcer.row (sign p) j).relabel (site p)

private theorem at_mem (p : Pattern n) (j : Fin 6) : rowAt p j∈rows p := List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩

private theorem at_hidden (p : Pattern n) (formed : WellFormed p) (i : Fin 4) (j : Fin 6) :
    p.hidden i∈(rowAt p j).map Prod.fst ↔ i∈edge j := by
  change p.hidden i∈[(p.external (port j)).1,p.hidden (first j).1,p.hidden (second j).1] ↔ _
  have eq {a b : Fin 4} : p.hidden a=p.hidden b ↔ a=b := ⟨formed.1 _ _,congrArg _⟩
  simp only [edge,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton,eq,
    Ne.symm (formed.2 _ _),false_or]

private theorem edges_unique : Function.Injective edge := by decide +kernel

private theorem row_unique (p : Pattern n) (formed : WellFormed p) (i j : Fin 6) (order : (rowAt p i).Perm (rowAt p j)) : i=j := by
  apply edges_unique
  ext t
  rw [←at_hidden p formed t i,←at_hidden p formed t j]
  exact (order.map Prod.fst).mem_iff

private theorem all_indices (F : Formula n) (p : Pattern n) (ok : check F p=true) :
    ∃order : Fin 6 ≃ Fin (inside p F).length,∀j,(rowAt p j).Perm ((inside p F).get (order j)) := by
  classical
  obtain ⟨formed,length_,expected,_⟩ := (check_iff ..).mp ok
  have chooseIndex (j : Fin 6) : ∃i : Fin (inside p F).length,(rowAt p j).Perm ((inside p F).get i) := by
    obtain ⟨c,hc,match_⟩ := expected _ (at_mem p j)
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hc
    exact ⟨i,eq.symm ▸ sameRow_perm match_⟩
  choose slot matches_ using chooseIndex
  have inj : Function.Injective slot := by
    intro j h same
    exact row_unique p formed j h ((matches_ j).trans (same ▸ (matches_ h).symm))
  let order := Equiv.ofBijective slot ((Fintype.bijective_iff_injective_and_card slot).mpr ⟨inj,by simp [length_]⟩)
  exact ⟨order,matches_⟩

private theorem at_count (p : Pattern n) (formed : WellFormed p) (i : Fin 4) (j : Fin 6) :
    countRow (p.hidden i) (rowAt p j)=(if (first j).1=i then 1 else 0)+(if (second j).1=i then 1 else 0) := by
  change [(p.external (port j)).1,p.hidden (first j).1,p.hidden (second j).1].count (p.hidden i)=_
  have eq {a b : Fin 4} : p.hidden a=p.hidden b ↔ a=b := ⟨formed.1 _ _,congrArg _⟩
  simp [List.count_cons,beq_iff_eq,formed.2,eq,Nat.add_comm]

private theorem split_degree (p : Pattern n) (F : Formula n) (i : Fin n) :
    degree (inside p F) i+degree (outside p F) i=degree F i := by
  induction F with
  | nil => rfl
  | cons c F ih => cases h : touches p c <;> simp [inside,outside,degree,h] at ih ⊢ <;> omega

private theorem measurable (F : Formula n) (v : Fin n) : degree F v=∑i : Fin F.length,countRow v (F.get i) := by
  rw [←List.sum_ofFn,←show (countRow v)∘F.get=(fun i=>countRow v (F.get i)) from rfl,←List.map_ofFn,List.ofFn_get]
  rfl

theorem valid_private_degree (F : Formula n) (p : Pattern n) (ok : check F p=true) (i : Fin 4) : degree F (p.hidden i)=3 := by
  obtain ⟨order,at_⟩ := all_indices F p ok
  have outside_zero (c : Clause n) (hc : c∈outside p F) : countRow (p.hidden i) c=0 := by
    apply List.count_eq_zero_of_not_mem
    intro member
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp member
    have touched := (touches_iff p c).mpr ⟨l,hl,i,eq.symm⟩
    have off := (List.mem_filter.mp hc).2
    simp [touched] at off
  have outside_sum : degree (outside p F) (p.hidden i)=0 := by
    have h := List.map_congr_left outside_zero
    simp only [degree,h,List.map_const',List.sum_replicate_nat,Nat.mul_zero]
  have identify := Fintype.sum_equiv order (fun j=>countRow (p.hidden i) (rowAt p j))
    (fun t=>countRow (p.hidden i) ((inside p F).get t)) (fun j=>((at_ j).map Prod.fst).count_eq _)
  rw [←split_degree p F,outside_sum,Nat.add_zero,measurable,←identify]
  simpa only [at_count p ((check_iff ..).mp ok).1] using local_private i

private theorem marked_name (F : Formula n) (p : Pattern n) (ok : check F p=true) (i : Fin 4) :
    (mask F).get (p.hidden i)=true := by simp [mask,Vector.get,valid_private_degree F p ok i]

private theorem covered_pair : ∀ a b : Fin 4,∃ j : Fin 6,a∈edge j ∧ b∈edge j := by decide +kernel

private theorem source_group (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (p : Pattern d) (ok : check G p=true) {a b : Fin 4} : ∃k i j,p.hidden a=pin e k i ∧ p.hidden b=pin e k j := by
  obtain ⟨t,ta,tb⟩ := covered_pair a b
  have guard := (check_iff ..).mp ok
  obtain ⟨row,mem,hit⟩ := guard.2.2.1 _ (at_mem p t)
  let r:=Inverse.piece (mask G).get row
  obtain ⟨k,j,actual⟩ := (pool_iff A e G view r).mp (List.mem_map.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩)
  have endpoint (v : Fin 4) (incident : v∈edge t) : ∃i,p.hidden v=pin e k i := by
    have inRow := ((sameRow_perm hit).map Prod.fst).mem_iff.mp ((at_hidden p guard.1 v t).mpr incident)
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp inRow
    have physical : p.hidden v∈r.hidden := List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨l,List.mem_filter.mpr ⟨hl,eq ▸ marked_name G p ok v⟩,eq⟩)
    rw [actual] at physical
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp physical
    exact ⟨i,ei.symm⟩
  obtain ⟨i,hi⟩ := endpoint a ta
  obtain ⟨j,hj⟩ := endpoint b tb
  exact ⟨k,i,j,hi,hj⟩

/-- An arbitrary accepted first match in a presented compiler output uses
all four, and only four, private sites of a unique original source clause. -/
theorem unique_block (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (p : Pattern d) (ok : check G p=true) : ∃!k,Finset.univ.image p.hidden=Inverse.cloud e k := by
  obtain ⟨k,i,_,picked,_⟩ := source_group A e G view p ok (a:=0) (b:=0)
  have contains_all : Finset.univ.image p.hidden⊆Inverse.cloud e k := by
    intro v hv
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h,a,t,same,b_it⟩ := source_group A e G view p ok (a:=0) (b:=b)
    obtain rfl : h=k := pin_block e (same.symm.trans picked)
    exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,b_it.symm⟩
  have form := ((check_iff ..).mp ok).1
  have inject : Function.Injective p.hidden := fun i j=>form.1 i j
  have same := Finset.eq_of_subset_of_card_le contains_all (by simp [Inverse.cloud,Finset.card_image_of_injective _ inject])
  exact ⟨k,same,fun l hl=>Inverse.cloud_injective e (hl.symm.trans same)⟩

/-- A directly observed set: the signed literals outside S in all clauses
which touch S. -/
def exposed (G : Formula n) (s : Finset (Fin n)) : Finset (Lit n) :=
  ((G.filter (fun c=>c.any (fun l=>l.1∈s))).flatMap (fun c=>c.filter (fun l=>l.1∉s))).toFinset

private theorem touched_names (p : Pattern n) (c : Clause n) :
    c.any (fun l=>decide (l.1∈Finset.univ.image p.hidden))=touches p c := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq,Finset.mem_image,Finset.mem_univ,true_and,touches_iff]

theorem exposed_match (F : Formula n) (p : Pattern n) (ok : check F p=true) :
    exposed F (Finset.univ.image p.hidden)=Finset.univ.image p.external := by
  obtain ⟨formed,_,given,all_⟩ := (check_iff ..).mp ok
  ext l
  change l∈((F.filter _).flatMap _).toFinset ↔ _
  simp only [touched_names,List.mem_toFinset,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,
    Finset.mem_image,Finset.mem_univ,true_and]
  have seen_names (c : Clause n) :
      (c.any fun l=>decide (∃i,p.hidden i=l.1))=touches p c := by
    simpa only [Finset.mem_image,Finset.mem_univ,true_and] using touched_names p c
  constructor
  · rintro ⟨c,h,member,free⟩
    obtain ⟨expectedRow,mc,match_⟩ := all_ c (List.mem_filter.mpr (by simpa only [seen_names] using h))
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mr
    have seen := (sameRow_perm match_).mem_iff.mp member
    change l∈[p.external (port j),(p.hidden (first j).1,(first j).2),(p.hidden (second j).1,(second j).2)] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl|rfl
    · exact ⟨port j,rfl⟩
    · exact (free ⟨_,rfl⟩).elim
    · exact (free ⟨_,rfl⟩).elim
  · rintro ⟨t,rfl⟩
    obtain ⟨j,rfl⟩ := all_ports t
    obtain ⟨c,mc,match_⟩ := given _ (at_mem p j)
    refine ⟨c,by simpa only [seen_names] using List.mem_filter.mp mc,(sameRow_perm match_).mem_iff.mp List.mem_cons_self,?_⟩
    rintro ⟨i,eq⟩
    exact formed.2 _ i eq.symm

/-- Even a reader proposing an alternative pattern must select one unique
physical source block and precisely its external signed literal set. -/
theorem unique_signed_block (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (p : Pattern d) (ok : check G p=true) : ∃!k,Finset.univ.image p.hidden=Inverse.cloud e k ∧
    Finset.univ.image p.external=Inverse.sourceLiterals A e k := by
  obtain ⟨k,sites,only⟩ := unique_block A e G view p ok
  let q:=rename e.toEmbedding (planted A k)
  have stable := presented_check _ _ e G view (compiled_check A k)
  have same : Finset.univ.image q.hidden=Inverse.cloud e k := by
    ext i
    simp [q,rename,planted,Inverse.cloud,pin,Function.comp_def]
  refine ⟨k,⟨sites,?_⟩,fun j hj=>only j hj.1⟩
  calc
    Finset.univ.image p.external=exposed G (Finset.univ.image p.hidden) := (exposed_match G p ok).symm
    _=exposed G (Finset.univ.image q.hidden) := by rw [sites,same]
    _=Finset.univ.image q.external := exposed_match G q stable
    _=Inverse.sourceLiterals A e k := rfl

end PhysicalPnp.ClauseLinearFold
