import Std.Tactic

namespace ReferenceReach

inductive Seen {V : Type} (root : V → Prop) (arc : V → V → Prop) : V → Prop where
  | seed {a} : root a → Seen root arc a
  | next {a b} : Seen root arc a → arc a b → Seen root arc b

variable {I V : Type} (root : I → V → Prop) (arc : I → V → V → Prop)

def unionRoot (v : V) : Prop := ∃ i, root i v
def unionArc (a b : V) : Prop := ∃ i, arc i a b

theorem include_reference {i : I} {v : V} (p : Seen (root i) (arc i) v) :
    Seen (unionRoot root) (unionArc arc) v := by
  induction p with
  | seed r => exact .seed ⟨i, r⟩
  | next _ e ih => exact .next ih ⟨i, e⟩

/-- When every reference has exactly the same reached set, changing the reference
    at every step does not create a new reached site. -/
theorem mix_references (one : I) (common : V → Prop)
    (agree : ∀ i v, Seen (root i) (arc i) v ↔ common v) (v : V) :
    Seen (unionRoot root) (unionArc arc) v ↔ common v := by
  constructor
  · intro p
    induction p with
    | seed r =>
      obtain ⟨i,ri⟩ := r
      exact (agree i _).mp (.seed ri)
    | next _ e ih =>
      obtain ⟨i,ei⟩ := e
      exact (agree i _).mp (.next ((agree i _).mpr ih) ei)
  · intro h
    exact include_reference root arc ((agree one v).mpr h)

/-- For a near-permutation extended to a bijection, the exceptional column is
    selected. Membership at every other column is fixed by its matched row. -/
theorem unique_columns {R C : Type} (mate : R → C) (onto : ∀ c, ∃ r, mate r = c)
    (free : R) (rows : R → Prop) (B D : C → Prop)
    (b_free : B (mate free)) (d_free : D (mate free))
    (b : ∀ r, r ≠ free → (B (mate r) ↔ ¬ rows r))
    (d : ∀ r, r ≠ free → (D (mate r) ↔ ¬ rows r)) :
    ∀ c, B c ↔ D c := by
  intro c
  obtain ⟨r, rfl⟩ := onto c
  by_cases eq : r = free
  · subst r
    exact ⟨fun _ => d_free, fun _ => b_free⟩
  · exact (b r eq).trans (d r eq).symm

#print axioms include_reference
#print axioms mix_references
#print axioms unique_columns
end ReferenceReach
