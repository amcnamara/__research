import Mathlib.Data.Fintype.Card

/-! For table masks f and g, a hit at a chosen entry only counts
if the disagreement in its group has size one or two. -/

namespace SparseParity
open Finset
variable {I Q : Type*} [Fintype I]

def touches (f g : I → Q → Bool) (a : I → Q) (i : I) : Prop :=
  f i (a i) ≠ g i (a i) ∧
    ∃ z : Q, ∀ j, f i j ≠ g i j → j = a i ∨ j = z

open scoped Classical in
noncomputable def hits (f g : I → Q → Bool) (a : I → Q) : Finset I :=
  univ.filter (touches f g a)

open scoped Classical in
theorem distant (f g : I → Q → Bool) (a b : I → Q)
    (lt : (hits f g b).card < (univ.filter fun i => a i ≠ b i).card) :
    ∃ i, ∃ j, j ≠ a i ∧ ((f i j ≠ g i j) ↔ j ≠ b i) := by
  by_contra hf
  refine Nat.not_le_of_lt lt (card_le_card ?_)
  intro i hi
  have hab := (mem_filter.mp hi).2
  unfold hits
  refine mem_filter.mpr ⟨mem_univ i, ?_, a i, ?_⟩
  · intro h
    exact hf ⟨i, b i, Ne.symm hab, by simp [h]⟩
  · intro j h
    by_cases h0 : j = a i
    · exact .inr h0
    left
    by_contra hj
    exact hf ⟨i, j, h0, iff_of_true h hj⟩

open scoped Classical in
theorem agreeOff (f g : I → Q → Bool) (a : I → Q)
    (agree : ∀ i j, j ≠ a i → f i j = g i j) :
    (univ.filter fun i => f i (a i) ≠ g i (a i)).card ≤ (hits f g a).card := by
  apply card_le_card
  intro i hi
  unfold hits
  refine mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2, a i, ?_⟩
  intro j hj
  left
  by_contra h
  exact hj (agree i j h)

#print axioms distant
#print axioms agreeOff
end SparseParity
