import PhysicalPnp.AnchoredWord

/-! All histories with the same longest suffix that starts a forbidden
pattern have the same transitions. The end positions of completed rules
are tested at the current time by the decision procedure. -/
namespace PhysicalPnp.AnchoredWord

def states (rules : List Ban) : List (List Bool) :=
  [] :: rules.flatMap (fun p => p.pattern.inits)

theorem mem_states (rules : List Ban) (q : List Bool) :
    q ∈ states rules ↔ q = [] ∨ ∃ p ∈ rules, q <+: p.pattern := by
  simp [states, List.mem_flatMap, List.mem_inits]

theorem prefix_mem (rules : List Ban) {u v : List Bool} (small : u <+: v)
    (hv : v ∈ states rules) : u ∈ states rules := by
  rw [mem_states] at hv ⊢
  rcases hv with rfl | ⟨p, hp, h⟩
  · exact Or.inl (List.prefix_nil.mp small)
  · exact Or.inr ⟨p, hp, small.trans h⟩

theorem pattern_mem {rules : List Ban} {p : Ban} (hp : p ∈ rules) :
    p.pattern ∈ states rules :=
  (mem_states ..).2 (Or.inr ⟨p, hp, List.prefix_rfl⟩)

def summary (rules : List Ban) : List Bool → List Bool
  | [] => []
  | a :: xs => if a :: xs ∈ states rules then a :: xs else summary rules xs

theorem summary_spec (rules : List Ban) (w : List Bool) :
    summary rules w ∈ states rules ∧ summary rules w <:+ w ∧
    ∀ q ∈ states rules, q <:+ w → q <:+ summary rules w := by
  induction w with
  | nil => exact ⟨by simp [summary, states], List.suffix_rfl, fun _ _ h => h⟩
  | cons a w ih =>
    simp only [summary]
    split
    next h => exact ⟨h, List.suffix_rfl, fun _ _ sub => sub⟩
    next h =>
      refine ⟨ih.1, ih.2.1.trans (List.suffix_cons a w), ?_⟩
      intro q mem sub
      rcases List.suffix_cons_iff.mp sub with rfl | shorter
      · contradiction
      · exact ih.2.2 q mem shorter

theorem suffix_summary {rules : List Ban} {q w : List Bool} (mem : q ∈ states rules) :
    q <:+ summary rules w ↔ q <:+ w :=
  ⟨fun h => h.trans (summary_spec rules w).2.1, (summary_spec rules w).2.2 q mem⟩

private theorem determined (rules : List Ban) (u v : List Bool)
    (same : ∀ q ∈ states rules, q <:+ u ↔ q <:+ v) : summary rules u = summary rules v := by
  have a := summary_spec rules u
  have b := summary_spec rules v
  have h := b.2.2 _ a.1 ((same _ a.1).mp a.2.1)
  have g := a.2.2 _ b.1 ((same _ b.1).mpr b.2.1)
  exact h.eq_of_length_le g.length_le

def nextState (rules : List Ban) (q : List Bool) (b : Bool) : List Bool :=
  summary rules (q ++ [b])

theorem transition (rules : List Ban) (w : List Bool) (b : Bool) :
    nextState rules (summary rules w) b = summary rules (w ++ [b]) := by
  apply determined
  intro q mem
  simp only [List.suffix_concat_iff]
  apply or_congr_right
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨t, rfl, h.trans (summary_spec rules w).2.1⟩
  · rintro ⟨t, rfl, h⟩
    exact ⟨t, rfl, (summary_spec rules w).2.2 t (prefix_mem rules ⟨[b], rfl⟩ mem) h⟩

theorem state_count (rules : List Ban) :
    (states rules).length = 1 + rules.length + (rules.map fun p => p.pattern.length).sum := by
  induction rules with
  | nil => rfl
  | cons p ps ih =>
    simp only [states, List.length_cons, List.flatMap_cons, List.length_append, List.length_inits,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

end PhysicalPnp.AnchoredWord
