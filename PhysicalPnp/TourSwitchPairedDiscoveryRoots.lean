import PhysicalPnp.TourSwitchPairedDiscovery
import PhysicalPnp.TourSwitchParseCount

/-! Every group in the recovered ordering is one actual cycle of whatever
base matching the public parser selected. The one-block board admits two
equivalent starting layers and still has exactly one pair of groups. -/
namespace PhysicalPnp.TourSwitchPairedDiscovery

open TourSwitchPaired (Vertex)
open TourSwitchLaneIndex (Block)
open private first_ok key_surj from PhysicalPnp.TourSwitchPairedDiscovery

private theorem one_link (p q : Key 0) : Link p q ↔ q = (finRotate 2 p.1,0) := by
  obtain ⟨l,i⟩ := p
  obtain ⟨r,j⟩ := q
  fin_cases l <;> fin_cases i <;> fin_cases r <;> fin_cases j <;> unfold Link <;> decide

theorem one_pair (e : Fin n ≃ Vertex 0) : ∃ u v : Fin n,
    order (groups (TourSwitchPaired.matrix e)) 1 = some [(u,v)] ∧
    key (e v) = (finRotate 2 (e u).1,0) := by
  let T := groups (TourSwitchPaired.matrix e)
  have dest (u v : Fin n) : get T.arrow u v = true ↔ key (e v) = (finRotate 2 (e u).1,0) :=
    (arrow_iff e u v).trans (one_link _ _)
  have allUniform (u : Fin n) : uniform T u = true := (uniform_iff T u).2 fun v hv w hw =>
    (same_iff e v w).2 (((dest u v).1 hv).trans ((dest u w).1 hw).symm)
  cases eq : (List.finRange n).find? (uniform T) with
  | none =>
    let u := e.symm (0,0,0)
    exact False.elim (List.find?_eq_none.mp eq u (List.mem_finRange u) (allUniform u))
  | some u =>
    obtain ⟨v,hv⟩ := key_surj e (finRotate 2 (e u).1,0)
    refine ⟨u,partner T u,?_,(dest u _).1 (first_ok u _ ⟨v,(dest u v).2 hv⟩)⟩
    change ((List.finRange n).find? (uniform T)).map _ = _
    rw [eq]
    rfl

theorem visits (start j : Block m) : j ∈ List.iterate (finRotate (m+1)) start (m+1) := by
  by_cases one : m = 0
  · subst m
    have eq : j = start := Fin.ext (by omega)
    simp [List.iterate, eq]
  · let B : TourSwitchParse.Board (m+1) := ⟨1, finRotate _, rotate_ne (by omega)⟩
    exact (B.mem_walk start j).2 ((TourSwitchSAT.rotation_cycle _).2 (Set.mem_univ _) (Set.mem_univ _))

/-- Because each source has precisely two possible matches, any two
sources which share a destination lie on the same parsed switch cycle. -/
theorem shared_root (B : TourSwitchParse.Board n) (A : TourSwitchParse.Matrix n)
    (spec : TourSwitchParse.Represents B A) (u v : Fin n)
    (common_ : get (groups A).same u v = true) : B.directory.root u = B.directory.root v := by
  obtain ⟨z, hu, hv⟩ := (common A u v).1 common_
  rcases (spec u z).1 hu with h | h <;> rcases (spec v z).1 hv with k | k
  all_goals simpa only [TourSwitchParse.Directory.root_next] using
    congrArg B.directory.root (B.base.injective (h.symm.trans k))

theorem directory_iff (e : Fin n ≃ Vertex m) (B : TourSwitchParse.Board n)
    (spec : TourSwitchParse.Represents B (TourSwitchPaired.matrix e)) (u v : Fin n) :
    B.directory.root u = B.directory.root v ↔ key (e u) = key (e v) := by
  have same := TourSwitchWeights.Paired.same_root_iff B.directory e spec u v
  exact ⟨fun eq => same.mp (Subtype.ext eq), fun eq => congrArg Subtype.val (same.mpr eq)⟩

theorem root_key (e : Fin n ≃ Vertex m) (B : TourSwitchParse.Board n)
    (spec : TourSwitchParse.Represents B (TourSwitchPaired.matrix e)) (u : Fin n) :
    key (e (B.directory.root u)) = key (e u) :=
  (directory_iff e B spec _ _).1 (B.directory.root_root u)

def asRoots (B : TourSwitchParse.Board n) (plan : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  let dir := B.directory
  plan.map fun p => (dir.root p.1, dir.root p.2)

theorem root_order (e : Fin n ≃ Vertex m) (B : TourSwitchParse.Board n)
    (spec : TourSwitchParse.Represents B (TourSwitchPaired.matrix e)) (positive : 0 < m) :
    ∃ (start : Block m) (plan : List (Fin n × Fin n)),
      order (groups (TourSwitchPaired.matrix e)) (m+1) = some plan ∧
      (asRoots B plan).map (keyPair e) = (List.iterate (finRotate (m+1)) start (m+1)).map pairs := by
  obtain ⟨start, plan, found, keys⟩ := recovered e positive
  refine ⟨start, plan, found, ?_⟩
  simpa [asRoots, keyPair, List.map_map, Function.comp_def, root_key e B spec] using keys

end PhysicalPnp.TourSwitchPairedDiscovery
