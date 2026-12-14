import Std

namespace TerminalCircuitsForceTheHiddenPlane

/-- Each component contributes its projected connectivity and can contain
at most one terminal. A separated terminal costs at least one rank. -/
structure Contribution where
  rank : Nat
  left : Nat
  right : Nat
  cost : left + right ≤ rank

theorem crossing (cs : List Contribution) :
    (cs.map Contribution.left).sum + (cs.map Contribution.right).sum ≤
    (cs.map Contribution.rank).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := c.cost
    omega

/-- A circuit of rank h on each side. A proper sublist is independent.
a and b are the dimensions of the hidden space in the two side spans. -/
theorem noLoss (h t u a b projected cut : Nat)
    (left : min h (h + 1 - t) ≤ a) (right : min h (h + 1 - u) ≤ b)
    (lc : a ≤ h) (rc : b ≤ h)
    (cost : t + u ≤ projected)
    (quotient : cut + h = projected + a + b) (cheap : cut ≤ h) :
    t = 0 ∧ u = 0 ∧ projected = 0 ∧ a = h ∧ b = h ∧ cut = h := by
  omega

/-- The dimension conclusion with the cost summed over actual components. -/
theorem forced (h a b cut : Nat) (cs : List Contribution)
    (left : min h (h + 1 - (cs.map Contribution.left).sum) ≤ a)
    (right : min h (h + 1 - (cs.map Contribution.right).sum) ≤ b)
    (lc : a ≤ h) (rc : b ≤ h)
    (quotient : cut + h = (cs.map Contribution.rank).sum + a + b)
    (cheap : cut ≤ h) :
    (cs.map Contribution.rank).sum = 0 ∧ a = h ∧ b = h ∧ cut = h := by
  exact (noLoss _ _ _ _ _ _ _ left right lc rc (crossing cs) quotient cheap).2.2

#print axioms crossing
#print axioms noLoss
#print axioms forced

end TerminalCircuitsForceTheHiddenPlane
