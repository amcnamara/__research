import PhysicalPnp.TourSwitchPairedGeometry
import PhysicalPnp.TourSwitchFrontierRaw

/-! Read the actual parser's roots in geometric block order. The base
matching can be either orientation in every group. Original numeric
vertices keep their identities throughout the transfer. -/
namespace PhysicalPnp.TourSwitchPaired.Geometry

open TourSwitchParse (Board Directory Represents)
open TourSwitchWeights.Paired (Key naming key representative same_root_iff key_representative)
open TourSwitchFrontier (Group rootGroup groups Region width)
variable {n m : ℕ} {B : Board (n+1)}

def rootAt (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (k : Key m) : Fin (n+1) :=
  D.root (representative e k)

def order (D : Directory B) (e : Fin (n+1) ≃ Vertex m) : List (Fin (n+1)) :=
  List.ofFn (fun j => rootAt D e (eventKey m j))

theorem order_perm (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e)) :
    (order D e).Perm D.roots := by
  let p := (eventKey m).trans (naming D e spec).symm
  have root (j : Event m) : (p j).val=rootAt D e (eventKey m j) := rfl
  have nd : (order D e).Nodup := List.nodup_ofFn_ofInjective
    (fun a b h => p.injective (Subtype.ext ((root a).trans (h.trans (root b).symm))))
  apply (List.perm_ext_iff_of_nodup nd D.roots_nodup).mpr
  intro i
  rw [order,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact List.mem_toFinset.mp ((p j).property)
  · intro hi
    let r : D.Root := ⟨i,List.mem_toFinset.mpr hi⟩
    obtain ⟨j,hj⟩ := p.surjective r
    exact ⟨j,(root j).symm.trans (congrArg Subtype.val hj)⟩

private theorem source_at (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (k : Key m) (s : Fin (n+1)) (hs : D.root s=rootAt D e k) : key e s=k := by
  have hr : D.atRoot s = D.atRoot (representative e k) := Subtype.ext hs
  exact ((same_root_iff D e spec ..).mp hr).trans (key_representative ..)

private theorem edge_touched (e : Fin (n+1) ≃ Vertex m) (s j : Fin (n+1))
    (edge : matrix e s j=true) : e j ∈ touched (key e s) := by
  obtain ⟨l,a,i⟩ := e s
  rcases of_decide_eq_true edge with h|h
  · rw [h]
    exact target_mem (source_mem _ _ _)
  · rw [h]
    exact target_mem (source_mem _ (finRotate 3 _) _)

theorem in_touched (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (k : Key m) (u : Fin n) (hu : u∈(rootGroup D (rootAt D e k)).scope) :
    e u.succ∈touched k := by
  obtain ⟨row,hrow,hpos⟩ := (Group.scope_iff ..).mp hu
  obtain ⟨s,hs,rfl⟩ := (TourSwitchFrontier.rootGroup_mem ..).mp hrow
  rw [←source_at D e spec k s hs]
  rcases hpos with src|dst|dst
  · change s=u.succ at src
    rw [←src]
    exact Finset.mem_union_left _ (source_mem ..)
  · change B.base s=u.succ at dst
    rw [←dst]
    exact edge_touched e s _ ((spec ..).2 (Or.inl rfl))
  · change B.base (B.switch s)=u.succ at dst
    rw [←dst]
    exact edge_touched e s _ ((spec ..).2 (Or.inr rfl))

def exception (e : Fin (n+1) ≃ Vertex m) : Region n :=
  Finset.univ.filter (fun u => e u.succ=(0,0,0))

theorem exception_card (e : Fin (n+1) ≃ Vertex m) : (exception e).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact Fin.succ_injective _ (e.injective
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))

theorem parsed_width (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e)) :
    width (groups D (order D e))≤6+(exception e).card := by
  rw [groups,order,List.map_ofFn]
  apply TourSwitchFrontier.width_of_windows _ (exception e) (fun v=>start (e v.succ)) 6
  intro j
  let k := eventKey m j
  let g := rootGroup D (rootAt D e k)
  have close (u : Fin n) (hu : u∈g.scope) : e u.succ∈touched k := in_touched D e spec k u hu
  constructor
  · have size := Finset.card_le_card_of_injOn (fun v : Fin n=>e v.succ) close
      (fun _ _ _ _ h=>Fin.succ_injective _ (e.injective h))
    exact size.trans (touched_card k)
  · intro v hv ordinary
    have wrap : e v.succ ≠ (0,0,0) := fun h=>ordinary (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simpa only [k,event_time] using touched_time k (e v.succ) (close v hv) wrap

theorem width_seven (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e)) :
    width (groups D (order D e))≤7 :=
  (parsed_width D e spec).trans (Nat.add_le_add_left (exception_card e) 6)

theorem width_six (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (root : e 0=(0,0,0)) : width (groups D (order D e))≤6 := by
  have empty : exception e=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i h
    exact Fin.succ_ne_zero i (e.injective ((Finset.mem_filter.mp h).2.trans root.symm))
  simpa only [empty,Finset.card_empty,Nat.add_zero] using parsed_width D e spec

end PhysicalPnp.TourSwitchPaired.Geometry
