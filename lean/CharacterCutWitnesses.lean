import Mathlib.Algebra.Group.Subgroup.Basic

namespace CharacterCut

theorem one_side {ι V : Type*} [AddCommGroup V] (P Q : AddSubgroup V) (u : ι → V)
    (unit : ∀ i, u i ∈ P ∨ u i ∈ Q)
    (pair : ∀ i j, i ≠ j → u i + u j ∈ P ∨ u i + u j ∈ Q) :
    (∀ i, u i ∈ P) ∨ (∀ i, u i ∈ Q) := by
  classical
  by_cases h : ∀ i, u i ∈ P
  · exact Or.inl h
  right
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hq := (unit i).resolve_left hi
  intro j
  by_cases eq : i = j
  · exact eq ▸ hq
  rcases unit j with hj | hj
  · rcases pair i j eq with hp | hs
    · exact False.elim (hi (by simpa using P.sub_mem hp hj))
    · simpa using Q.sub_mem hs hq
  · exact hj

theorem link {V : Type*} [AddCommGroup V] (P Q : AddSubgroup V) (x y : V)
    (hx : x ∈ P) (hy : y ∈ Q) (edge : x+y ∈ P ∨ x+y ∈ Q) :
    (y ∈ P ∧ y ∈ Q) ∨ (x ∈ P ∧ x ∈ Q) := by
  rcases edge with h | h
  · exact Or.inl ⟨by simpa using P.sub_mem h hx, hy⟩
  · exact Or.inr ⟨hx, by simpa using Q.sub_mem h hy⟩

#print axioms one_side
#print axioms link
end CharacterCut
