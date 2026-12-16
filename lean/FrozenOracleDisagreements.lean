import Mathlib.Data.Finset.Card

/-!
Read answers of the full oracle only on the named coordinates.
All indirect answers used by the predicate stay fixed. The assignment
in a transcript comes from one globally consistent answer per name.
-/
namespace FrozenOracle
open Finset

variable {Q : Type} [DecidableEq Q]

structure Transcript (Q : Type) where
  seen : Finset Q
  answer : Q → Bool

def Forces (p : Transcript Q) (yes : (Q → Bool) → Prop) :=
  ∀ y, (∀ q ∈ p.seen, y q = p.answer q) → yes y

def flip (x : Q → Bool) (s : Finset Q) (q : Q) : Bool :=
  if q ∈ s then !(x q) else x q

def wrong (x : Q → Bool) (p : Transcript Q) : Finset Q :=
  p.seen.filter fun q => p.answer q ≠ x q

theorem localChange {p : Transcript Q} {yes : (Q → Bool) → Prop}
    (x : Q → Bool) (h : Forces p yes) : yes (flip x (wrong x p)) := by
  apply h
  intro q hq
  by_cases hit : p.answer q = x q
  · simp [flip, wrong, hit]
  · have bad : q ∈ wrong x p := mem_filter.mpr ⟨hq, hit⟩
    rw [flip, if_pos bad]
    cases hx : x q <;> cases hp : p.answer q <;> simp_all

def Many (r bound : ℕ) (yes : (Q → Bool) → Prop) (x : Q → Bool) :=
  ∃ blocks : Fin r → Finset Q,
    (∀ i, (blocks i).Nonempty ∧ (blocks i).card ≤ bound ∧ yes (flip x (blocks i))) ∧
    (∀ i j, i < j → Disjoint (blocks i) (blocks j))

/-- The hypothetical paths are allowed to disagree with reality at many bits.
Even queries after the first wrong answer are paid and remembered. -/
theorem separated {r bound : ℕ} {yes : (Q → Bool) → Prop}
    {x : Q → Bool} (no : ¬yes x) (tr : Fin r → Transcript Q)
    (forced : ∀ i, Forces (tr i) yes)
    (size : ∀ i, (tr i).seen.card ≤ bound)
    (past : ∀ i j, i < j → ∀ q ∈ (tr i).seen, q ∈ (tr j).seen → (tr j).answer q = x q) :
    Many r bound yes x := by
  refine ⟨fun i => wrong x (tr i), ?_, ?_⟩
  · intro i
    refine ⟨?_, (card_le_card (filter_subset _ _)).trans (size i), localChange x (forced i)⟩
    by_contra empty
    apply no
    apply forced i
    intro q hq
    exact Eq.symm (by
      by_contra h
      exact empty ⟨q, mem_filter.mpr ⟨hq, h⟩⟩)
  · intro i j lt
    apply disjoint_left.mpr
    intro q hi hj
    obtain ⟨seen, wrongValue⟩ := mem_filter.mp hj
    exact wrongValue (past i j lt q (mem_filter.mp hi).1 seen)

#print axioms localChange
#print axioms separated
end FrozenOracle
