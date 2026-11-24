import PhysicalPnp.TourSwitchPairedFrontier

/-! Processing all groups from one layer before their partners forces the
generic color-table constructor to keep every unpinned vertex at one cut.
This concerns the constructor's actual dimension on the original graph. -/
namespace PhysicalPnp.TourSwitchFrontier

theorem mem_sites_iff (gs : List (Group n)) (u : Fin n) :
    u∈sites gs ↔ ∃ g∈gs, u∈g.scope := by
  induction gs with
  | nil => simp [sites]
  | cons g gs ih => simp [sites,ih]

theorem width_after (past : Region n) (left right : List (Group n)) :
    widthFrom (past ∪ sites left) right ≤ widthFrom past (left++right) := by
  induction left generalizing past with
  | nil => simp [sites]
  | cons g gs ih =>
    rw [List.cons_append,widthFrom,sites,←Finset.union_assoc]
    exact le_trans (ih (past∪g.scope)) (le_max_right ..)

theorem width_ceiling (past : Region n) (gs : List (Group n)) : widthFrom past gs≤n := by
  induction gs generalizing past with
  | nil => simp [widthFrom]
  | cons g gs ih =>
    exact max_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (bag past g gs)) (ih _)

theorem width_at_full_cut (left right : List (Group n)) (a : sites left=Finset.univ)
    (b : sites right=Finset.univ) : width (left++right)=n := by
  refine Nat.le_antisymm (width_ceiling ..) ?_
  have bound := (live_width (∅ ∪ sites left) right).trans (width_after ∅ left right)
  simpa only [width,live,a,b,Finset.empty_union,Finset.inter_self,Finset.card_univ,Fintype.card_fin] using bound

end PhysicalPnp.TourSwitchFrontier

namespace PhysicalPnp.TourSwitchPaired.Geometry
open TourSwitchLaneIndex (Block)
open TourSwitchParse (Board Directory Represents)
open TourSwitchWeights.Paired (Key key representative same_root_iff key_representative)
open TourSwitchFrontier (Group rootGroup groups Region width sites)
variable {n m : ℕ} {B : Board (n+1)}

private theorem root_key (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (s : Fin (n+1)) : rootAt D e (key e s)=D.root s :=
  congrArg Subtype.val ((same_root_iff D e spec ..).2 (key_representative e (key e s)))

private theorem source_scope (D : Directory B) (u : Fin n) :
    u∈(rootGroup D (D.root u.succ)).scope :=
  (Group.scope_iff ..).2 ⟨_,(TourSwitchFrontier.rootGroup_mem ..).2 ⟨u.succ,rfl,rfl⟩,Or.inl rfl⟩

private theorem target_scope (D : Directory B) (e : Fin (n+1) ≃ Vertex m)
    (spec : Represents B (matrix e)) (s : Fin (n+1)) (u : Fin n) (hit : straight m (e s)=e u.succ) :
    u∈(rootGroup D (D.root s)).scope := by
  have edge : matrix e s u.succ=true := decide_eq_true (Or.inl hit.symm)
  obtain left|right := (spec ..).mp edge
  · exact (Group.scope_iff ..).2 ⟨_,(TourSwitchFrontier.rootGroup_mem ..).2 ⟨s,rfl,rfl⟩,Or.inr (Or.inl left.symm)⟩
  · exact (Group.scope_iff ..).2 ⟨_,(TourSwitchFrontier.rootGroup_mem ..).2 ⟨s,rfl,rfl⟩,Or.inr (Or.inr right.symm)⟩

def layerRoots (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (l : Fin 2) :=
  List.ofFn (fun i : Block m=>rootAt D e (l,i))

theorem layer_sites_of_mem (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (l : Fin 2) (rs : List (Fin (n+1))) (all : ∀i,rootAt D e (l,i)∈rs) :
    sites (groups D rs)=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  rw [TourSwitchFrontier.mem_sites_iff]
  have member (s : Fin (n+1)) (lay : (e s).1=l) : rootGroup D (D.root s)∈groups D rs := by
    rw [←root_key D e spec s]
    apply List.mem_map_of_mem
    simpa only [key,lay] using all (e s).2.2
  by_cases lay : (e u.succ).1=l
  · exact ⟨_,member _ lay,source_scope D u⟩
  · let s := e.symm ((straight m).symm (e u.succ))
    have hit : straight m (e s)=e u.succ := by simp [s]
    have rot : finRotate 2 (e s).1=(e u.succ).1 := congrArg Prod.fst hit
    have where_ := (by decide : ∀ a b c : Fin 2,finRotate 2 a=b → b≠c → a=c) _ _ _ rot lay
    exact ⟨_,member s where_,target_scope D e spec s u hit⟩

/-- Each half may use any internal order and the numerical root zero may be anywhere. -/
theorem width_blocked_of_mem (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (first second : List (Fin (n+1))) (a : ∀i,rootAt D e (0,i)∈first) (b : ∀i,rootAt D e (1,i)∈second) :
    width (groups D (first++second))=n := by
  rw [groups,List.map_append]
  exact TourSwitchFrontier.width_at_full_cut _ _
    (layer_sites_of_mem D e spec 0 first a) (layer_sites_of_mem D e spec 1 second b)

theorem width_blocked (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e)) :
    width (groups D (layerRoots D e 0 ++ layerRoots D e 1))=n :=
  width_blocked_of_mem D e spec _ _ (fun i=>List.mem_ofFn.mpr ⟨i,rfl⟩) (fun i=>List.mem_ofFn.mpr ⟨i,rfl⟩)

end PhysicalPnp.TourSwitchPaired.Geometry
