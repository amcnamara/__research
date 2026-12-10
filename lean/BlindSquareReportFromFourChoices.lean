import Std

namespace BlindSquareReportFromFourChoices

def arrows (s x y a b : Bool) : Prop :=
  (x = true → (if s then b else a) = true) ∧
  (y = true → (if s then a else b) = true)

instance (s x y a b : Bool) : Decidable (arrows s x y a b) := by unfold arrows; infer_instance

def report (p q a b : Bool) : Option (Bool × Bool × Bool × Bool) :=
  if a != b then none
  else if a then some (false, false, true, false)
  else if p == q then some (!p, p, false, true)
  else none

/-- All four installed two-by-two permutations, including the two independent reverse choices.
The final coordinate of the reported tuple is the common auxiliary bit. -/
theorem exact_local_report (p q a b x y z t : Bool) :
    (arrows p x y t false ∧ arrows q t false x y ∧
     arrows a t z true false ∧ arrows b true false t z) ↔
      report p q a b = some (x, y, z, t) := by
  cases p <;> cases q <;> cases a <;> cases b <;>
    cases x <;> cases y <;> cases z <;> cases t <;> decide

#print axioms exact_local_report
end BlindSquareReportFromFourChoices
