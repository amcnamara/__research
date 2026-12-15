import Std

namespace TwoSharedNamesAfterAParityLift

-- u names shared, c components on the possibly unbalanced side, m
-- components hit by the projected line, 2*t names on that line.
theorem twoNames (c a u m t : Nat)
    (connected : a=0 → c=1)
    (boundary : u+a=c+2) (touch : m ≤ c)
    (even : m ≤ t) (active : 1 ≤ t)
    (outside : 2*t+(c-m) ≤ u) : t=1 := by
  by_cases h : a=0
  · have := connected h
    omega
  · omega

-- Compare the regular factors alone after quotienting the lifted columns.
-- The rank of their incidence graph on names counts all incidences. The
-- original projected graph counts distinct names, minus components.
theorem forestAfterException
    (occurrences names factors components remainder extra : Nat)
    (rankFormula : occurrences + components + extra =
      names + factors + remainder)
    (nonneg : names + factors ≤ occurrences + components)
    (budget : remainder ≤ 1) :
    (extra=0 ∧ occurrences+components ≤ names+factors+1) ∨
    (extra=1 ∧ occurrences+components = names+factors) := by
  omega

-- Many parallel attachments can give an unbounded cycle count before
-- removing the exceptional factor. K_(2,a) has 2*a edges on a+2 nodes.
theorem excess (a : Nat) (ha : 1 ≤ a) :
    (a+a+1) - (a+2) = a-1 := by
  omega

#print axioms twoNames
#print axioms forestAfterException
#print axioms excess

end TwoSharedNamesAfterAParityLift
