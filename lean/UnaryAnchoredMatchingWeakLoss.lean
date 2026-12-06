import Std.Tactic

namespace UnaryAnchoredMatchingWeakLoss

/-- Labels 0,...,5 are roles 0,1 at each of three levels. Label 6 is untouched. -/
abbrev Label := Fin 7

def price (a b : Nat) : Nat :=
  if a / 3 = b / 3 then (if a % 3 = b % 3 then 2 else 1)
  else (if a % 3 = b % 3 then 0 else 2)

def fill (a : Label) (level : Nat) := if a.val = 6 then 3 + level else a.val

def nineCosts (a b : Label) : Nat :=
  ((List.range 3).flatMap (fun x => (List.range 3).map
    (fun y => price (fill a x) (fill b y)))).sum

theorem fair_level_cost : ∀ a b : Label,
    nineCosts a b =
      (if a.val = 6 ∨ b.val = 6 then 12 else 9 * price a.val b.val) := by decide

/-- Counts use units of one third of a failed compact clause. -/
theorem charge_untouched (untouched incident meanThirds physical optimum : Nat)
    (degree : incident ≤ 2 * untouched)
    (paid : meanThirds + 3 * untouched ≤ 3 * physical + incident)
    (opt : 3 * optimum ≤ meanThirds) :
    3 * optimum + untouched ≤ 3 * physical := by omega

#print axioms fair_level_cost
#print axioms charge_untouched
end UnaryAnchoredMatchingWeakLoss
