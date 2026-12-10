import Std

namespace HallSupportRectangle

/-- A consecutive injection assigned every hole in the rectangle its own slot.
    Rotating all slots by a fixed-point-free permutation gives a legal injection. -/
theorem shifted_assignment {I J : Type} (hole : I → J → Prop) (slots : I → J)
    (rotate : J → J) (hslots : ∀ x y, slots x = slots y → x = y)
    (hrotate : ∀ a b, rotate a = rotate b → a = b)
    (hmove : ∀ a, rotate a ≠ a)
    (reserved : ∀ x j, hole x j → j = slots x) :
    (∀ x y, rotate (slots x) = rotate (slots y) → x = y) ∧
    (∀ x, ¬hole x (rotate (slots x))) := by
  constructor
  · intro x y h
    exact hslots x y (hrotate _ _ h)
  · intro x h
    exact hmove _ (reserved x _ h)

/-- A named near matching uses at most one column per affected row. Deciding
    its retained half once per row makes one whole public host contain it. -/
def keepHalf (split : C → Bool) (selected : R → Option C) (i : R) : Bool :=
  match selected i with
  | none => false
  | some j => split j

theorem retain_installed {split : C → Bool} {selected : R → Option C}
    (i : R) (j : C) (edge : selected i = some j) :
    keepHalf split selected i = split j := by
  simp [keepHalf, edge]

#print axioms shifted_assignment
#print axioms retain_installed
end HallSupportRectangle
