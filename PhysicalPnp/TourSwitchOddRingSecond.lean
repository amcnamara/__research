import PhysicalPnp.TourSwitchOddRingRaw

/-! At the second group of any order, both layers encountered at the first
group are still live. The second group supplies a third layer, possibly a
fourth. The fixed root costs at most one of those color coordinates. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm
open TourSwitchParse (Board Directory Represents)
open TourSwitchFrontier (Group Region rootGroup groups sites bag width widthFrom)

variable {B : Board (n+1)} (D : Directory B) (e : Fin (n+1) ≃ Vertex m)
  (p : Base m) (spec : Represents B (matrix e p))

private theorem distinct_steps (l : Lane m) : rot m (rot m l)≠l := by
  intro twice
  have full : (rot m).IsCycleOn (Finset.univ : Finset (Lane m)) := by simpa using TourSwitchSAT.rotation_cycle (side m)
  have fixed : (rot m ^ 2) l=l := by simpa [pow_two,mul_apply] using twice
  have divides := (full.pow_apply_eq (Finset.mem_univ l)).mp fixed
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (show 2<side m by unfold side; omega)
    (by simpa using divides)

private theorem extra_layer (l k : Lane m) (ne : l≠k) :
    ∃ z, z≠l ∧ z≠rot m l ∧ (z=k ∨ z=rot m k) := by
  by_cases h : k=rot m l
  · subst k
    exact ⟨_,distinct_steps l,rot_moves _,Or.inr rfl⟩
  · exact ⟨k,ne.symm,h,Or.inl rfl⟩

include spec in
/-- Every site of the first group belongs to at least one unprocessed group. -/
private theorem still_live (r : Fin (n+1)) (rs : List (Fin (n+1)))
    (ord : (r::rs).Perm D.roots) : (rootGroup D r).scope⊆sites (groups D rs) := by
  let l := (e r).1
  have root := ord.mem_iff.mp (List.mem_cons_self ..)
  have neighbor (k : Lane m) (ne : k≠l) :
      ∃ q∈rs, q∈D.roots ∧ (e q).1=k := by
    let q := D.root (e.symm (k,0))
    have hk : (e q).1=k := (root_layer D e p spec _).trans (by simp)
    have hq : q∈D.roots := (D.mem_roots _).mpr (D.root_root _)
    have qr : q≠r := fun h => ne (hk.symm.trans (congrArg (fun a => (e a).1) h))
    exact ⟨q,(List.mem_cons.mp (ord.mem_iff.mpr hq)).resolve_left qr,hq,hk⟩
  intro i hi
  apply (TourSwitchFrontier.mem_sites_iff ..).mpr
  rcases (scope_iff D e p spec r root i).mp hi with here|here
  · have prev : (rot m).symm l ≠ l := fun h => rot_moves l (by rw [←h,Equiv.apply_symm_apply,h])
    obtain ⟨q,hq,rootq,layer⟩ := neighbor _ prev
    exact ⟨_,List.mem_map_of_mem (f:=rootGroup D) hq,(scope_iff D e p spec q rootq i).mpr
      (Or.inr (by rw [layer,Equiv.apply_symm_apply]; exact here))⟩
  · obtain ⟨q,hq,rootq,layer⟩ := neighbor _ (rot_moves l)
    exact ⟨_,List.mem_map_of_mem (f:=rootGroup D) hq,(scope_iff D e p spec q rootq i).mpr
      (Or.inl (here.trans layer.symm))⟩

private theorem second_bag (first second : Group n) (tail : List (Group n))
    (live : first.scope⊆sites (second::tail)) :
    (first.scope∪second.scope).card≤width (first::second::tail) := by
  have includes : first.scope∪second.scope⊆bag first.scope second tail := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,live h⟩)
    · by_cases seen : i∈first.scope
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨seen,live seen⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,seen⟩)
  change _≤max _ (widthFrom (∅∪first.scope) (second::tail))
  rw [Finset.empty_union]
  exact (Finset.card_le_card includes).trans ((Nat.le_max_left _ _).trans (Nat.le_max_right ..))

include spec in
private theorem three_strips (r t : Fin (n+1)) (hr : r∈D.roots) (ht : t∈D.roots) (different : r≠t) :
    3*side m-1≤((rootGroup D r).scope ∪ (rootGroup D t).scope).card := by
  let l := (e r).1
  let k := (e t).1
  have ne : l≠k := fun h => different (((D.mem_roots r).mp hr).symm.trans
    (((roots_iff D e p spec r t).mpr h).trans ((D.mem_roots t).mp ht)))
  obtain ⟨z,zl,znext,loc⟩ := extra_layer l k ne
  let U := strip e l ∪ strip e (rot m l) ∪ strip e z
  have card : U.card=3*side m := by
    rw [show U=strip e l ∪ strip e (rot m l) ∪ strip e z from rfl,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨disjoint_strips e _ _ zl.symm,disjoint_strips e _ _ znext.symm⟩),
      Finset.card_union_of_disjoint (disjoint_strips e _ _ (rot_moves l).symm)]
    simp only [strip_card]
    omega
  have subset : unpinned U⊆(rootGroup D r).scope∪(rootGroup D t).scope := by
    intro i hi
    have cases_ : ((e i.succ).1=l ∨ (e i.succ).1=rot m l) ∨ (e i.succ).1=z := by
      simpa only [unpinned,U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,mem_strip] using hi
    rcases cases_ with a|a
    · exact Finset.mem_union_left _ ((scope_iff D e p spec r hr i).mpr a)
    · exact Finset.mem_union_right _ ((scope_iff D e p spec t ht i).mpr
        (loc.imp (fun h => a.trans h) (fun h => a.trans h)))
  have pinned := pin_cost U
  rw [card] at pinned
  exact le_trans (by omega : 3*side m-1≤(unpinned U).card) (Finset.card_le_card subset)

include spec in
theorem second_cut (order : List (Fin (n+1))) (ord : order.Perm D.roots) :
    3*side m-1≤width (groups D order) := by
  have length := ord.length_eq.trans (root_count D e p spec)
  cases order with
  | nil => simp [side] at length
  | cons r rs =>
    cases rs with
    | nil => simp [side] at length
    | cons t tail =>
      have hr : r∈D.roots := ord.mem_iff.mp (List.mem_cons_self ..)
      have ht : t∈D.roots := ord.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have dis := (List.nodup_cons.mp (ord.nodup_iff.mpr D.roots_nodup)).1
      have ne : r≠t := fun h => dis (List.mem_cons.mpr (Or.inl h))
      exact (three_strips D e p spec r t hr ht ne).trans
        (second_bag _ _ _ (still_live D e p spec r (t::tail) ord))

theorem raw_second (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    3*side m-1≤TourSwitchFrontier.widthAt hint (size m) (word m yes) := by
  obtain ⟨B,hit⟩ := parsed m yes
  change _≤((TourSwitchParse.parse (size m) (word m yes)).map _).getD 0
  rw [hit]
  exact second_cut B.directory (number m) (base m yes) (parsed_spec m yes B hit) _
    (TourSwitchFrontier.orderFor_perm _ hint)

end PhysicalPnp.TourSwitchOddRing
