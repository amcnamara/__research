/-! Kernel filtration of the strict blocks in a recovered domination order.
    R j i means a matrix can send coordinate i to coordinate j. -/

namespace HiddenLiteralLayers

variable {I : Type} [DecidableEq I]

abbrev V (I : Type) := I → Bool

def unit (j i : I) (x : V I) : V I := fun k => if j = k then x i else false

def layer (J : (V I → V I) → Prop) : Nat → V I → Prop
  | 0, x => ∀ i, x i = false
  | h+1, x => ∀ A, J A → layer J h (A x)

def below (R : I → I → Prop) : Nat → I → Prop
  | 0, _ => False
  | h+1, i => ∀ j, R j i → below R h j

/-- Along a strict block a unit may transfer a single input bit. Conversely
    every output one comes from at least one allowed nonzero input. -/
theorem support (R : I → I → Prop) (J : (V I → V I) → Prop)
    (has : ∀ j i, R j i → J (unit j i))
    (only : ∀ A, J A → ∀ x j, A x j = true → ∃ i, R j i ∧ x i = true)
    (h : Nat) (x : V I) :
    layer J h x ↔ ∀ i, x i = true → below R h i := by
  induction h generalizing x with
  | zero =>
    constructor
    · intro empty i one
      have z : x i = false := empty i
      exact Bool.noConfusion (z.symm.trans one)
    · intro impossible i
      cases v : x i with
      | false => rfl
      | true => exact (impossible i v).elim
  | succ h ih =>
    constructor
    · intro here i one j edge
      exact (ih _).mp (here _ (has j i edge)) j (by unfold unit; rw [if_pos rfl]; exact one)
    · intro allowed A hA
      apply (ih _).mpr
      intro j out
      obtain ⟨i,edge,one⟩ := only A hA x j out
      exact allowed i one j edge

#print axioms support

end HiddenLiteralLayers
