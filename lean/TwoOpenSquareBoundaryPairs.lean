import Std

namespace OpenSquare

inductive Colour where
  | red | green | blue
  deriving DecidableEq

open Colour

instance (P : Colour → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P red ∧ P green ∧ P blue) (by
    constructor
    · rintro ⟨r, g, b⟩ x
      cases x <;> assumption
    · exact fun h => ⟨h red, h green, h blue⟩)

instance (P : Colour → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (P red ∨ P green ∨ P blue) (by
    constructor
    · rintro (r | g | b)
      · exact ⟨red, r⟩
      · exact ⟨green, g⟩
      · exact ⟨blue, b⟩
    · rintro ⟨x, h⟩
      cases x
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))

def good (a b c : Colour) : Bool :=
  a != b && a != c && b != c

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem square :
    ∀ a b c d : Colour,
      ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ↔
        ∃ x y z w : Colour, good a x y = true ∧ good b z w = true ∧
          good c x z = true ∧ good d y w = true := by
  decide +kernel

#print axioms square

end OpenSquare
