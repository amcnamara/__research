import PhysicalPnp.TourSwitchFlagSync

/-! One equality per publicly named row enforces a common switch bit
across every occurrence of each name. A fixed row can be left unnamed.
The construction stores both the label table and one anchor per name. -/
namespace PhysicalPnp.TourSwitchFlagSync

def anchor (labels : Vector (Option (Fin k)) n) (name : Fin k) : Option (Fin n) :=
  (List.finRange n).find? (fun i=>labels.get i == some name)

def anchors (labels : Vector (Option (Fin k)) n) : List (Tie n) :=
  let reps := Vector.ofFn (anchor labels)
  (List.finRange n).filterMap (fun i => ((labels.get i).bind reps.get).map (i,·))

theorem anchors_length (labels : Vector (Option (Fin k)) n) : (anchors labels).length ≤ n := by
  unfold anchors
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

private theorem at_anchor (labels : Vector (Option (Fin k)) n) (i : Fin n) (name : Fin k)
    (at_ : labels.get i=some name) : ∃ j,anchor labels name=some j ∧ labels.get j=some name := by
  cases eq : anchor labels name with
  | none =>
    have miss := List.find?_eq_none.mp eq i (List.mem_finRange i)
    exact False.elim (miss (by simp [at_]))
  | some j => exact ⟨j,rfl,beq_iff_eq.mp (List.find?_some (p:=fun i=>labels.get i == some name) eq)⟩

theorem mem_anchors (labels : Vector (Option (Fin k)) n) (t : Tie n) : t∈anchors labels ↔
    ∃ name,labels.get t.1=some name ∧ anchor labels name=some t.2 := by
  rcases t with ⟨a,b⟩
  simp only [anchors,List.mem_filterMap,List.mem_finRange,true_and,Option.map_eq_some_iff,
    Option.bind_eq_some_iff,Prod.mk.injEq,Prod.exists]
  constructor
  · rintro ⟨i,j,⟨key,h,rep⟩,rfl,rfl⟩
    exact ⟨key,h,by simpa [Vector.get] using rep⟩
  · rintro ⟨key,h,rep⟩
    exact ⟨a,b,⟨key,h,by simpa [Vector.get] using rep⟩,rfl,rfl⟩

theorem anchors_iff (labels : Vector (Option (Fin k)) n) (F : Fin n → Bool) :
    Agrees (anchors labels) F ↔ ∃ bits : Fin k → Bool, ∀ i name,labels.get i=some name → F i=bits name := by
  constructor
  · intro tied
    refine ⟨fun name => (anchor labels name).any F,?_⟩
    intro i name h
    obtain ⟨j,yes,_⟩ := at_anchor labels i name h
    simpa [yes] using tied (i,j) ((mem_anchors labels (i,j)).2 ⟨name,h,yes⟩)
  · rintro ⟨bits,covered⟩ t mem
    obtain ⟨key,at_,rep⟩ := (mem_anchors labels t).1 mem
    have same := beq_iff_eq.mp (List.find?_some (p:=fun i=>labels.get i == some key) rep)
    exact (covered t.1 key at_).trans (covered t.2 key same).symm

end PhysicalPnp.TourSwitchFlagSync
