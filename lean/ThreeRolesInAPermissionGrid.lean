import Std.Tactic

namespace ThreeRolesInAPermissionGrid

def forwardAndBack (row col cell : Bool) : Bool :=
  (!row || !col || cell) && (!row || !cell || col)

def fits (cell mark r₁ r₂ r₃ c₁ c₂ c₃ : Bool) : Bool :=
  (!mark || r₁ || r₂) && (!cell || mark || r₃) &&
  forwardAndBack r₁ c₁ cell && forwardAndBack r₂ c₂ cell && forwardAndBack r₃ c₃ cell

theorem physical_cell : ∀ cell mark r₁ r₂ r₃ c₁ c₂ c₃ : Bool,
    fits cell mark r₁ r₂ r₃ c₁ c₂ c₃ = true →
    cell = ((r₁ && c₁) || (r₂ && c₂) || (r₃ && c₃)) := by decide

theorem complete_cell : ∀ r₁ r₂ r₃ c₁ c₂ c₃ : Bool,
    (!r₁ || !r₂) && (!r₁ || !r₃) && (!r₂ || !r₃) = true →
    fits ((r₁ && c₁) || (r₂ && c₂) || (r₃ && c₃))
      (r₁ || r₂) r₁ r₂ r₃ c₁ c₂ c₃ = true := by decide

#print axioms physical_cell
#print axioms complete_cell
end ThreeRolesInAPermissionGrid
