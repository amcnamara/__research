import PhysicalPnp.TourSwitchFrontier

/-! A scheduling certificate for frontier width. Each ordinary vertex
may appear in two consecutive positions. The exceptional vertices are
charged once to every bag. -/
namespace PhysicalPnp.TourSwitchFrontier

private theorem occurrence (gs : List (Group n)) (v : Fin n) :
    v∈sites gs ↔ ∃ j : Fin gs.length, v∈(gs.get j).scope := by
  induction gs with
  | nil => simp [sites]
  | cons g gs ih =>
    rw [sites,Finset.mem_union,ih]
    change _ ↔ ∃ j : Fin (gs.length+1), v∈((g::gs).get j).scope
    rw [Fin.exists_fin_succ]
    rfl

private theorem scheduled (exception : Region n) (start : Fin n → ℤ) (c : ℕ)
    (gs : List (Group n)) (t : ℤ) (past : Region n)
    (before : ∀v∈past, v∉exception → start v<t)
    (slots : ∀ j : Fin gs.length, (gs.get j).scope.card≤c ∧
      ∀v∈(gs.get j).scope, v∉exception → start v≤t+j.val ∧ t+j.val≤start v+1) :
    widthFrom past gs≤c+exception.card := by
  induction gs generalizing past t with
  | nil => simp [widthFrom]
  | cons g gs ih =>
    have now := slots (0 : Fin (gs.length+1))
    have includeBag : bag past g gs ⊆ g.scope ∪ exception := by
      intro v present
      by_cases rare : v∈exception
      · exact Finset.mem_union_right _ rare
      apply Finset.mem_union_left
      rcases Finset.mem_union.mp present with seen|fresh_
      · obtain ⟨old,still⟩ := Finset.mem_inter.mp seen
        rcases Finset.mem_union.mp still with here|later
        · exact here
        · obtain ⟨j,there⟩ := (occurrence gs v).mp later
          have early := before v old rare
          have late := ((slots j.succ).2 v there rare).2
          simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at late
          omega
      · exact (Finset.mem_sdiff.mp fresh_).1
    refine (max_le_iff.mpr ⟨(Finset.card_le_card includeBag).trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add_right now.1 _)),?_⟩)
    apply ih (t+1)
    · intro v hv outside
      rcases Finset.mem_union.mp hv with old|new_
      · have := before v old outside
        omega
      · have early := (now.2 v new_ outside).1
        simp only [Fin.val_zero,Nat.cast_zero,add_zero] at early
        omega
    · intro j
      obtain ⟨bound,time⟩ := slots j.succ
      exact ⟨bound,fun v hv rare => by
        have w := time v hv rare
        simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at w
        constructor <;> omega⟩

theorem width_of_windows (groups : Fin count → Group n) (exception : Region n)
    (start : Fin n → ℤ) (c : ℕ)
    (slots : ∀j, (groups j).scope.card≤c ∧ ∀v∈(groups j).scope, v∉exception →
      start v≤j.val ∧ (j.val:ℤ)≤start v+1) :
    width (List.ofFn groups) ≤ c+exception.card := by
  apply scheduled exception start c _ 0 ∅ (by simp)
  intro j
  simpa only [List.get_eq_getElem,List.getElem_ofFn,zero_add] using
    slots (j.cast List.length_ofFn)

end PhysicalPnp.TourSwitchFrontier
