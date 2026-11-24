import PhysicalPnp.ClauseSyndromeTransversalConnectivity

/-! A prescribed label set is matchable precisely when it does not fill an
ungrounded component having too few incident cells. Only the individual
components returned by the public equality-class compiler appear in the
test. Its criterion on a raw syndrome retains the separate Gaussian equation
coupling these components. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal.Graph

open ClauseEqualityQuotient (rep)

private theorem node_eq (a : Signal r) (tiny : a.card≤1) {i : Fin r} (inside : i∈a) :
    node a=i.succ := by
  have present : a.Nonempty := ⟨i,inside⟩
  rw [node,dif_pos present,(Finset.card_le_one.mp tiny) _ (a.min'_mem present) _ inside]

private theorem neighbor_class (cs : List (Cell r)) (axes : Axis.Aligned cs) {i : Fin r}
    {j : Fin cs.length} (hit : Axis.Offers (cs.get j) i) :
    rep (pairs cs) i.succ = rep (pairs cs) (node (cs.get j).left) := by
  have tiny := axes _ (List.get_mem cs j)
  rcases hit with left|right
  · rw [node_eq _ tiny.1 left]
  · have edge : (node (cs.get j).left,node (cs.get j).right)∈pairs cs :=
      List.mem_map_of_mem (f:=fun c : Cell r=>(node c.left,node c.right)) (List.get_mem cs j)
    rw [←node_eq _ tiny.2 right]
    exact (ClauseEqualityQuotient.model_agrees _ _ _ edge).symm

private theorem disjoint_neighbors (cs : List (Cell r)) (axes : Axis.Aligned cs)
    {a b : Fin (r+1)} (diff : a≠b) : Disjoint (neighborhood cs (component cs a))
      (neighborhood cs (component cs b)) := by
  apply Finset.disjoint_left.mpr
  intro j ha hb
  obtain ⟨i,hi,ia⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨u,hu,ub⟩ := Finset.mem_biUnion.mp hb
  have p := neighbor_class cs axes (i:=i) (j:=j) (by simpa [Axis.neighbors] using ia)
  have q := neighbor_class cs axes (i:=u) (j:=j) (by simpa [Axis.neighbors] using ub)
  exact diff (((mem_component ..).mp hi).symm.trans (p.trans (q.symm.trans ((mem_component ..).mp hu))))

/-- Includes degenerate empty components and the root with the empty rail.
Only ungrounded components entirely contained in the requested labels matter. -/
theorem individual_components (cs : List (Cell r)) (axes : Axis.Aligned cs) (t : Signal r) :
    Axis.Represents cs t ↔ ∀a : Fin (r+1),rep (pairs cs) 0≠a → component cs a⊆t →
      (component cs a).card≤(neighborhood cs (component cs a)).card := by
  constructor
  · exact fun match_ _ _ sub=>match_budget cs t match_ _ sub
  · intro rooms
    apply (component_hall cs axes t).mpr
    intro s sub closed
    let roots := s.image (fun i=>rep (pairs cs) i.succ)
    have cover : roots.biUnion (component cs)=s := by
      ext i
      constructor
      · intro m
        obtain ⟨a,atRoot,inside⟩ := Finset.mem_biUnion.mp m
        obtain ⟨j,js,rfl⟩ := Finset.mem_image.mp atRoot
        exact (inside_component cs axes closed js).1 inside
      · intro m
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ m,(mem_component ..).mpr rfl⟩
    have cells : roots.biUnion (fun a=>neighborhood cs (component cs a))=neighborhood cs s := by
      rw [←cover,neighborhood,Finset.biUnion_biUnion]
      rfl
    have separate : (roots : Set (Fin (r+1))).PairwiseDisjoint (component cs) := by
      intro a _ b _ diff
      apply Finset.disjoint_left.mpr
      intro i p q
      exact diff (((mem_component ..).mp p).symm.trans ((mem_component ..).mp q))
    have unused : (roots : Set (Fin (r+1))).PairwiseDisjoint (fun a=>neighborhood cs (component cs a)) :=
      fun _ _ _ _ diff=>disjoint_neighbors cs axes diff
    have left := Finset.card_biUnion separate
    have right := Finset.card_biUnion unused
    rw [cover] at left
    rw [cells] at right
    rw [left,right]
    apply Finset.sum_le_sum
    intro a mem
    obtain ⟨i,ins,rfl⟩:=Finset.mem_image.mp mem
    have h := inside_component cs axes closed ins
    exact rooms _ h.2 (h.1.trans sub)

/-- A measured syndrome reduces to a binary coefficient equation with one
forbidden full request on each deficient, ungrounded component. -/
theorem original_output (cs : List (Cell r)) (t : Signal r) :
    t∈outputs cs ↔ ∃u : Signal (Independent.basis cs).length,
      Independent.mix (Independent.basis cs) u=t ∧
      ∀a, rep (pairs (Independent.axisCells cs)) 0≠a → component (Independent.axisCells cs) a⊆u →
        (component (Independent.axisCells cs) a).card≤
          (neighborhood (Independent.axisCells cs) (component (Independent.axisCells cs) a)).card := by
  simp only [Independent.fiber_matching cs t,individual_components _ (Independent.aligned cs)]

end PhysicalPnp.ClauseSyndrome.Transversal.Graph
