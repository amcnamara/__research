import PhysicalPnp.TourSwitchPairedGeometry

/-! Recover the switch groups and their directed adjacency from the public
matrix alone. Products are Boolean matrix products with existential, rather
than parity, sums. All intermediate rows are stored before the next product. -/
namespace PhysicalPnp.TourSwitchPairedDiscovery

open TourSwitchLaneIndex (Block)
open TourSwitchPaired (Vertex turn straight graph)
open TourSwitchParse (Matrix)
open private front back from PhysicalPnp.TourSwitchPairedGeometry

abbrev Key (m : ℕ) := Fin 2 × Block m
def key (u : Vertex m) : Key m := (u.1, u.2.2)

abbrev Grid (n : ℕ) := Vector (Vector Bool n) n
def get (grid : Grid n) (i j : Fin n) := (grid.get i).get j
def store (A : Matrix n) : Grid n := Vector.ofFn fun i => Vector.ofFn (A i)
def product (A B : Grid n) : Grid n :=
  let sites := List.finRange n
  store fun i j => sites.any fun k => get A i k && get B k j

structure Groups (n : ℕ) where
  same : Grid n
  arrow : Grid n

def groups (A : Matrix n) : Groups n :=
  let cells := store A
  let shared := product cells (store fun i j => get cells j i)
  let next := product shared cells
  ⟨shared, product next shared⟩

@[simp] theorem get_store (A : Matrix n) (i j : Fin n) : get (store A) i j = A i j := by
  simp [get, store, Vector.get]

theorem product_iff (A B : Grid n) (i j : Fin n) :
    get (product A B) i j = true ↔ ∃ k, get A i k = true ∧ get B k j = true := by
  simp [product, List.any_eq_true]

theorem common (A : Matrix n) (i j : Fin n) :
    get (groups A).same i j = true ↔ ∃ k, A i k = true ∧ A j k = true := by
  simp only [groups, product_iff, get_store]

theorem group_edges (A : Matrix n) (i j : Fin n) :
    get (groups A).arrow i j = true ↔ ∃ p q,
      get (groups A).same i p = true ∧ A p q = true ∧ get (groups A).same q j = true := by
  change get (product (product (groups A).same (store A)) (groups A).same) i j = true ↔ _
  simp only [product_iff, get_store]
  constructor
  · rintro ⟨q, ⟨p, same, edge⟩, dst⟩
    exact ⟨p,q,same,edge,dst⟩
  · rintro ⟨p,q,same,edge,dst⟩
    exact ⟨q,⟨p,same,edge⟩,dst⟩

@[simp] theorem turn_key (u : Vertex m) : key (turn m u) = key u := rfl

private theorem lane_overlap (a b : Fin 3) :
    ∃ c : Fin 3, (c = a ∨ c = finRotate 3 a) ∧ (c = b ∨ c = finRotate 3 b) := by
  revert a b
  decide +kernel

theorem common_canonical (u v : Vertex m) :
    (∃ z, graph m u z = true ∧ graph m v z = true) ↔ key u = key v := by
  constructor
  · rintro ⟨z, first, second⟩
    simp only [graph, decide_eq_true_eq] at first second
    rcases first with h | h <;> rcases second with k | k
    all_goals simpa only [turn_key] using congrArg key ((straight m).injective (h.symm.trans k))
  · obtain ⟨l,a,i⟩ := u
    obtain ⟨l',b,i'⟩ := v
    rintro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨c, h, k⟩ := lane_overlap a b
    refine ⟨straight m (l,c,i), ?_, ?_⟩
    · rcases h with rfl | rfl <;> simp [graph, TourSwitchPaired.turn_site]
    · rcases k with rfl | rfl <;> simp [graph, TourSwitchPaired.turn_site]

theorem same_iff (e : Fin n ≃ Vertex m) (u v : Fin n) :
    get (groups (TourSwitchPaired.matrix e)).same u v = true ↔ key (e u) = key (e v) := by
  rw [common, ←common_canonical]
  constructor
  · rintro ⟨w,h,k⟩; exact ⟨e w,h,k⟩
  · rintro ⟨w,h,k⟩; exact ⟨e.symm w,by simpa [TourSwitchPaired.matrix] using h,
      by simpa [TourSwitchPaired.matrix] using k⟩

def Link (p q : Key m) : Prop :=
  if p.1 = 0 then q = (1,p.2)
  else q = (0,p.2) ∨ q = (0,finRotate (m+1) p.2)

private theorem straight_link (u : Vertex m) : Link (key u) (key (straight m u)) := by
  obtain ⟨l,a,i⟩ := u
  fin_cases l
  · change Link (key (0,a,i)) (key (straight m (0,a,i)))
    rw [front]
    rfl
  · change Link (key (1,a,i)) (key (straight m (1,a,i)))
    rw [back]
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem edge_link (u v : Vertex m) (edge : graph m u v = true) :
    Link (key u) (key v) := by
  rcases of_decide_eq_true edge with rfl | rfl
  · exact straight_link u
  · simpa only [turn_key] using straight_link (turn m u)

private theorem link_edge (p q : Key m) (link : Link p q) :
    ∃ u v : Vertex m, key u = p ∧ key v = q ∧ graph m u v = true := by
  obtain ⟨l,i⟩ := p
  fin_cases l
  · change q = (1,i) at link
    subst q
    exact ⟨(0,0,i),straight m (0,0,i),rfl,rfl,decide_eq_true (Or.inl rfl)⟩
  · change q = (0,i) ∨ q = (0,finRotate (m+1) i) at link
    rcases link with rfl | rfl
    · exact ⟨(1,0,i),straight m (1,0,i),rfl,by rw [back]; rfl,decide_eq_true (Or.inl rfl)⟩
    · exact ⟨(1,2,i),straight m (1,2,i),rfl,by rw [back]; rfl,decide_eq_true (Or.inl rfl)⟩

/-- On *every* vertex renumbering, X_i leads only to Y_i, and Y_i leads
exactly to X_i and X_(i+1); the two destinations coincide for one block. -/
theorem arrow_iff (e : Fin n ≃ Vertex m) (u v : Fin n) :
    get (groups (TourSwitchPaired.matrix e)).arrow u v = true ↔ Link (key (e u)) (key (e v)) := by
  rw [group_edges]
  simp only [same_iff]
  constructor
  · rintro ⟨p,q,h,edge,k⟩
    rw [h, ←k]
    exact edge_link _ _ edge
  · intro link
    obtain ⟨p,q,h,k,edge⟩ := link_edge _ _ link
    exact ⟨e.symm p,e.symm q,by simpa using h.symm,by simpa [TourSwitchPaired.matrix] using edge,
      by simpa using k⟩

end PhysicalPnp.TourSwitchPairedDiscovery
