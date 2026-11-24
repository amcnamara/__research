import PhysicalPnp.ClauseLinearFoldDegree

/-! Simultaneously recover source clauses from the original public rows.
Classify names once by degree. Within each triple, the two private names
form an edge of a four-vertex complete graph. The union of all private edges
meeting that edge identifies its entire block. Separate physical blocks
retain separate keys even if they encode identical signed source clauses. -/
namespace PhysicalPnp.ClauseLinearFold.Inverse

open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source)
open ClauseLinearCover (data aux mount formula)
open ClauseLinearForcer (first second port)
open ClauseLocalBlocks (Presentation)
open Std.Sat (CNF)
open private rowPartner from PhysicalPnp.ClauseOccurrenceQuotientPacking

structure Piece (n : ℕ) where
  hidden : Finset (Fin n)
  visible : Finset (Lit n)
  deriving DecidableEq

def piece (marked : Fin n→Bool) (c : Clause n) : Piece n :=
  ⟨((c.filter (fun l=>marked l.1)).map Prod.fst).toFinset,(c.filter (fun l=> !(marked l.1))).toFinset⟩

def pieces (F : Formula n) : List (Piece n) := let frozen:=mask F; F.map (piece frozen.get)

def neighborhood (pool : Finset (Piece n)) (r : Piece n) : Finset (Fin n) :=
  (pool.filter (fun s=>¬Disjoint r.hidden s.hidden)).biUnion Piece.hidden

def tags (F : Formula n) : List (Finset (Fin n) × Finset (Lit n)) :=
  let rs:=pieces F
  let pool:=rs.toFinset
  rs.map (fun r=>(neighborhood pool r,r.visible))

def gather (tagged : Finset (Finset (Fin n) × Finset (Lit n))) (s : Finset (Fin n)) : Finset (Lit n) :=
  (tagged.filter (fun kv=>kv.1=s)).biUnion Prod.snd

def records (F : Formula n) : List (Finset (Fin n) × Finset (Lit n)) :=
  let t:=tags F
  let bank:=t.toFinset
  (t.map Prod.fst).dedup.map (fun k=>(k,gather bank k))

private def pin (e : Fin (n+m*4)≃Fin d) (k : Fin m) : Fin 4 ↪ Fin d :=
  ⟨fun i=>e (aux n k i),fun _ _ eq=>congrArg Prod.snd (Sum.inr.inj ((ClauseLinearCover.index n m).injective (e.injective eq)))⟩

private theorem pin_block (e : Fin (n+m*4)≃Fin d) {k l : Fin m} {i j : Fin 4}
    (eq : pin e k i=pin e l j) : k=l :=
  congrArg Prod.fst (Sum.inr.inj ((ClauseLinearCover.index n m).injective (e.injective eq)))

def cloud (e : Fin (n+m*4)≃Fin d) (k : Fin m) : Finset (Fin d) := Finset.univ.map (pin e k)

theorem cloud_injective (e : Fin (n+m*4)≃Fin d) : Function.Injective (cloud e) := by
  intro k l eq
  have member : pin e k 0∈cloud e l := eq ▸ Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  obtain ⟨j,_,equal⟩ := Finset.mem_map.mp member
  exact pin_block e equal.symm

def externalLit (A : Source n m) (e : Fin (n+m*4)≃Fin d) (k : Fin m) (j : Fin 3) : Lit d :=
  (e (data m (A k j).1),(A k j).2)

def sourceLiterals (A : Source n m) (e : Fin (n+m*4)≃Fin d) (k : Fin m) : Finset (Lit d) :=
  Finset.univ.image (externalLit A e k)

private def edge (j : Fin 6) : Finset (Fin 4) := {(first j).1,(second j).1}
private def part (A : Source n m) (e : Fin (n+m*4)≃Fin d) (k : Fin m) (j : Fin 6) : Piece d :=
  ⟨(edge j).map (pin e k),{externalLit A e k (port j)}⟩

private theorem piece_perm (b : Fin n→Bool) {c d : Clause n} (order : c.Perm d) : piece b c=piece b d := by
  have sets {α : Type} [DecidableEq α] {l r : List α} (p : l.Perm r) : l.toFinset=r.toFinset := by ext x; simp [p.mem_iff]
  exact congrArg₂ Piece.mk (sets ((order.filter _).map _)) (sets (order.filter _))

private theorem placed (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (k : Fin m) (j : Fin 6) : piece (mask G).get ((mount A k j).relabel e)=part A e k j := by
  obtain ⟨ordinary,private_⟩ := marked A e G view
  change piece _ [(e (data m (A k (port j)).1),(A k (port j)).2),(e (aux n k (first j).1),(first j).2),
    (e (aux n k (second j).1),(second j).2)]=_
  simp [piece,part,edge,pin,ordinary,private_,externalLit]

private theorem pool_iff (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (r : Piece d) : r∈pieces G ↔ ∃k j,r=part A e k j := by
  have pattern := placed A e G view
  obtain ⟨H,outer,inner⟩ := view
  constructor
  · intro mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    have rev : List.Forall₂ List.Perm G H := inner.flip.imp (fun _ _ q=>q.symm)
    obtain ⟨w,mw,perm⟩ := rowPartner rev hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (outer.mem_iff.mpr mw)
    obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mk
    exact ⟨k,j,(piece_perm _ perm).trans (pattern k j)⟩
  · rintro ⟨k,j,rfl⟩
    have mc : mount A k j∈formula A := List.mem_flatMap.mpr ⟨k,List.mem_finRange k,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
    obtain ⟨w,mw,perm⟩ := rowPartner inner (outer.mem_iff.mp (List.mem_map.mpr ⟨_,mc,rfl⟩))
    exact List.mem_map.mpr ⟨w,mw,(piece_perm _ perm).symm.trans (pattern k j)⟩

private theorem four : ∀j : Fin 6,∀x : Fin 4,∃h : Fin 6,x∈edge h ∧ ¬Disjoint (edge j) (edge h) := by decide +kernel

private theorem recover_key (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (k : Fin m) (j : Fin 6) : neighborhood (pieces G).toFinset (part A e k j)=cloud e k := by
  ext v
  constructor
  · intro member
    obtain ⟨r,selected,inside⟩ := Finset.mem_biUnion.mp member
    obtain ⟨belongs,adjacent⟩ := Finset.mem_filter.mp selected
    obtain ⟨l,h,rfl⟩ := (pool_iff A e G view r).mp (List.mem_toFinset.mp belongs)
    obtain ⟨u,left,right⟩ := Finset.not_disjoint_iff.mp adjacent
    obtain ⟨p,_,ep⟩ := Finset.mem_map.mp left
    obtain ⟨q,_,eq⟩ := Finset.mem_map.mp right
    obtain rfl : k=l := pin_block e (ep.trans eq.symm)
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp inside
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩
  · intro member
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨h,ha,overlap⟩ := four j a
    obtain ⟨b,bj,bh⟩ := Finset.not_disjoint_iff.mp overlap
    apply Finset.mem_biUnion.mpr
    refine ⟨part A e k h,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((pool_iff A e G view _).mpr ⟨k,h,rfl⟩),?_⟩,
      Finset.mem_map.mpr ⟨a,ha,rfl⟩⟩
    exact Finset.not_disjoint_iff.mpr ⟨pin e k b,Finset.mem_map.mpr ⟨b,bj,rfl⟩,Finset.mem_map.mpr ⟨b,bh,rfl⟩⟩

private theorem all_ports : ∀t : Fin 3,∃j : Fin 6,port j=t := by decide +kernel

private theorem tag_iff (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (z : Finset (Fin d) × Finset (Lit d)) : z∈tags G ↔ ∃k t,z=(cloud e k,{externalLit A e k t}) := by
  constructor
  · intro member
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
    obtain ⟨k,j,rfl⟩ := (pool_iff A e G view r).mp hr
    exact ⟨k,port j,Prod.ext (recover_key A e G view k j) rfl⟩
  · rintro ⟨k,t,rfl⟩
    obtain ⟨j,rfl⟩ := all_ports t
    exact List.mem_map.mpr ⟨_,(pool_iff A e G view _).mpr ⟨k,j,rfl⟩,Prod.ext (recover_key A e G view k j) rfl⟩

private theorem recover_literals (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d)
    (view : Presentation e (formula A) G) (k : Fin m) : gather (tags G).toFinset (cloud e k)=sourceLiterals A e k := by
  ext l
  constructor
  · intro member
    obtain ⟨r,chosen,inside⟩ := Finset.mem_biUnion.mp member
    obtain ⟨appears,key⟩ := Finset.mem_filter.mp chosen
    obtain ⟨h,j,rfl⟩ := (tag_iff A e G view r).mp (List.mem_toFinset.mp appears)
    obtain rfl : h=k := cloud_injective e key
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(Finset.mem_singleton.mp inside).symm⟩
  · intro member
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_biUnion.mpr ⟨(cloud e k,{externalLit A e k j}),Finset.mem_filter.mpr ⟨?_,rfl⟩,by simp⟩
    exact List.mem_toFinset.mpr ((tag_iff A e G view _).mpr ⟨k,j,rfl⟩)

/-- The output contains exactly one record per source clause. Distinct
private quartets distinguish repeated source clauses. Each signed literal
set uses the actual public external addresses. -/
theorem record_iff (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G)
    (z : Finset (Fin d) × Finset (Lit d)) : z∈records G ↔ ∃k,z=(cloud e k,sourceLiterals A e k) := by
  constructor
  · intro mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    obtain ⟨k,j,rfl⟩ := (tag_iff A e G view r).mp hr
    exact ⟨k,Prod.ext rfl (recover_literals A e G view k)⟩
  · rintro ⟨k,rfl⟩
    apply List.mem_map.mpr
    exact ⟨cloud e k,List.mem_dedup.mpr (List.mem_map.mpr ⟨_,(tag_iff A e G view _).mpr ⟨k,0,rfl⟩,rfl⟩),
      Prod.ext rfl (recover_literals A e G view k)⟩

theorem distinct_keys (F : Formula n) : ((records F).map Prod.fst).Nodup := by
  simp [records,List.map_map,Function.comp_def,List.nodup_dedup]

theorem record_count (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (formula A) G) :
    (records G).length=m := by
  have exactKeys : ((records G).map Prod.fst).toFinset=Finset.univ.image (cloud e) := by
    ext s
    constructor
    · intro h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨k,rfl⟩ := (record_iff A e G view r).mp hr
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,(record_iff A e G view _).mpr ⟨k,rfl⟩,rfl⟩)
  have count := congrArg Finset.card exactKeys
  simpa [List.toFinset_card_of_nodup (distinct_keys G),Finset.card_image_of_injective _ (cloud_injective e)] using count

end PhysicalPnp.ClauseLinearFold.Inverse
