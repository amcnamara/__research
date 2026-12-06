import Std.Tactic

namespace AffineTerminalRestrictions

/-- A homogeneous child can always take false, and can take true iff enabled. -/
def allows (enabled bit : Bool) : Prop := bit = false ∨ enabled = true

def join (a b c : Bool) : Bool := a && (b || c)

theorem joined_port : ∀ a b c : Bool,
    (∃ x y z : Bool, allows a x ∧ allows b y ∧ allows c z ∧
      (x ^^ y ^^ z) = false ∧ x = true) ↔ join a b c = true := by
  unfold allows
  decide

theorem recursive_restrictions : ∀ a : Bool,
    join a false true = a ∧ join true a false = a := by decide

/-- Sum the five vertex checks of a subdivided K4. -/
theorem force_zero : ∀ a b c d e f g t : Bool,
    (a ^^ b ^^ f) = false → (c ^^ d ^^ g) = false →
    (a ^^ c ^^ e) = false → (b ^^ d ^^ e) = false →
    (f ^^ g ^^ t) = false → t = false := by decide

#print axioms joined_port
#print axioms recursive_restrictions
#print axioms force_zero
end AffineTerminalRestrictions
