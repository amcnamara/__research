import PhysicalPnp.TourSwitchOddRingDirectory

/-! The scope of a recovered switch is exactly two complete neighboring
layers, with numerical color zero omitted. Consequently every root order
encounters a large bag, irrespective of the matching returned by the parser. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm
open TourSwitchParse (Board Directory Represents)
open TourSwitchFrontier (Group Region groups rootGroup width widthFrom)

variable {B : Board (n+1)} (D : Directory B) (e : Fin (n+1) ≃ Vertex m) (p : Base m)
  (spec : Represents B (matrix e p))

include spec in
theorem scope_iff (r : Fin (n+1)) (root : r∈D.roots) (i : Fin n) :
    i∈(rootGroup D r).scope ↔ (e i.succ).1=(e r).1 ∨ (e i.succ).1=rot m (e r).1 := by
  have self := (D.mem_roots r).mp root
  rw [Group.scope_iff]
  constructor
  · rintro ⟨row,mem,touch⟩
    obtain ⟨j,rooted,rfl⟩ := (TourSwitchFrontier.rootGroup_mem ..).mp mem
    have layer := (roots_iff D e p spec j r).mp (rooted.trans self.symm)
    rcases touch with here|next|next
    · exact Or.inl (here ▸ layer)
    · right
      have h := (of_decide_eq_true ((spec j i.succ).mpr (Or.inl next.symm))).1
      exact h.trans (congrArg (rot m) layer)
    · right
      have h := (of_decide_eq_true ((spec j i.succ).mpr (Or.inr next.symm))).1
      exact h.trans (congrArg (rot m) layer)
  · rintro (here|next)
    · have hasRoot := ((roots_iff D e p spec i.succ r).mpr here).trans self
      exact ⟨_,(TourSwitchFrontier.rootGroup_mem ..).mpr ⟨i.succ,hasRoot,rfl⟩,Or.inl rfl⟩
    · let j := e.symm ((e r).1,(p (e r).1).symm (e i.succ).2)
      have hasRoot := ((roots_iff D e p spec j r).mpr (by simp [j])).trans self
      have incident : matrix e p j i.succ=true := by
        simp [matrix,edge,j,next]
      obtain left|right := (spec ..).mp incident
      · exact ⟨_,(TourSwitchFrontier.rootGroup_mem ..).mpr ⟨j,hasRoot,rfl⟩,Or.inr (Or.inl left.symm)⟩
      · exact ⟨_,(TourSwitchFrontier.rootGroup_mem ..).mpr ⟨j,hasRoot,rfl⟩,Or.inr (Or.inr right.symm)⟩

def unpinned (s : Finset (Fin (n+1))) : Region n := Finset.univ.filter (fun i => i.succ∈s)

theorem pin_cost (s : Finset (Fin (n+1))) : s.card≤(unpinned s).card+1 := by
  have subset : s⊆insert 0 ((unpinned s).image Fin.succ) := by
    intro j
    refine Fin.cases (fun _ => Finset.mem_insert_self ..) (fun i hi => ?_) j
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ (by simpa [unpinned] using hi))
  exact (Finset.card_le_card subset).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le 1))

theorem disjoint_strips (e : Fin n ≃ Vertex m) (l k : Lane m) (different : l≠k) :
    Disjoint (strip e l) (strip e k) := by
  apply Finset.disjoint_left.mpr
  intro i a b
  exact different (((mem_strip e i l).mp a).symm.trans ((mem_strip e i k).mp b))

include spec in
theorem scope_shape (r : Fin (n+1)) (root : r∈D.roots) :
    (rootGroup D r).scope=unpinned (strip e (e r).1 ∪ strip e (rot m (e r).1)) := by
  ext i
  simp only [scope_iff D e p spec r root,unpinned,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_union,mem_strip]

include spec in
theorem scope_lower (r : Fin (n+1)) (root : r∈D.roots) : 2*side m-1≤(rootGroup D r).scope.card := by
  rw [scope_shape D e p spec r root]
  have bound := pin_cost (strip e (e r).1 ∪ strip e (rot m (e r).1))
  rw [Finset.card_union_of_disjoint (disjoint_strips e _ _ (Ne.symm (rot_moves _))),
    strip_card,strip_card] at bound
  omega

private theorem scope_width (past : Region n) (gs : List (Group n)) (g : Group n) (mem : g∈gs) :
    g.scope.card≤widthFrom past gs := by
  induction gs generalizing past with
  | nil => simp at mem
  | cons h gs ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · refine (Finset.card_le_card (show g.scope ⊆ TourSwitchFrontier.bag past g gs from ?_)).trans (Nat.le_max_left ..)
      intro i
      simp only [TourSwitchFrontier.bag,TourSwitchFrontier.live,TourSwitchFrontier.fresh,
        TourSwitchFrontier.sites,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
      tauto
    · exact (ih _ later).trans (Nat.le_max_right ..)

include spec in
theorem all_orders (order : List (Fin (n+1))) (ord : order.Perm D.roots) :
    2*side m-1≤width (groups D order) := by
  let r := D.root 0
  have root : r∈D.roots := (D.mem_roots _).mpr (D.root_root _)
  exact (scope_lower D e p spec r root).trans
    (scope_width ∅ _ _ (List.mem_map_of_mem (f:=rootGroup D) (ord.mem_iff.mpr root)))

end PhysicalPnp.TourSwitchOddRing
