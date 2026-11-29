import Std.Tactic

namespace RetainedRowSyndromeOrbit

def rowValue {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: rest, x => x a != rowValue rest x

theorem rowTranslate {α : Type} (row : List α) (x z : α → Bool) :
    rowValue row (fun a => x a != z a) = (rowValue row x != rowValue row z) := by
  induction row with
  | nil => rfl
  | cons a rest ih =>
    simp only [rowValue, ih]
    cases x a <;> cases z a <;> cases rowValue rest x <;> cases rowValue rest z <;> rfl

def inOrbit {α ι : Type} (rows : ι → List α) (h v : ι → Bool) : Prop :=
  ∃ x : α → Bool, ∀ j, v j = (h j != rowValue (rows j) x)

theorem shiftStep {α ι : Type} (rows : ι → List α) (h v : ι → Bool) (z : α → Bool)
    (hv : inOrbit rows h v) : inOrbit rows h (fun j => v j != rowValue (rows j) z) := by
  obtain ⟨x, hx⟩ := hv
  refine ⟨fun a => x a != z a, fun j => ?_⟩
  change (v j != rowValue (rows j) z) = _
  rw [hx j, rowTranslate]
  cases h j <;> cases rowValue (rows j) x <;> cases rowValue (rows j) z <;> rfl

private theorem twice (a b : Bool) : ((a != b) != b) = a := by
  cases a <;> cases b <;> rfl

/-- Every actual site shift permutes each chosen orbit of row errors,
including an alternative orbit of this same incidence matrix. -/
theorem shiftPreservesOrbit {α ι : Type} (rows : ι → List α) (h v : ι → Bool) (z : α → Bool) :
    inOrbit rows h (fun j => v j != rowValue (rows j) z) ↔ inOrbit rows h v := by
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := shiftStep rows h _ z hv
    exact ⟨x, fun j => by simpa only [twice] using hx j⟩
  · exact shiftStep rows h v z

#print axioms rowTranslate
#print axioms shiftPreservesOrbit

end RetainedRowSyndromeOrbit
