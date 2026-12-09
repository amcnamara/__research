import Std

namespace PlanarCutEndpointSectors

/-- A vertex flip interchanges its cut and uncut copies, including multiplicity. -/
theorem cubic_local_optimum (uncut crossing : Nat)
    (degree : uncut + crossing = 3) (maximal : uncut ≤ crossing) : uncut ≤ 1 := by
  omega

/-- The clean deficits at the two sides of one cut sum to its total uncut weight. -/
theorem two_shore_deficits (zerozero oneone left right : Nat)
    (leftFormula : 3*left = zerozero + 2*oneone)
    (rightFormula : 3*right = oneone + 2*zerozero) :
    left+right = zerozero+oneone ∧ min left right ≤ (zerozero+oneone)/2 := by
  omega

/-- Integer tickets for the sector's floor and the word's relative gap give the
    ticket at their summed gap under a common denominator. -/
theorem sector_and_local_ticket (a b d j maxFloor maxGap : Nat)
    (hfloor : d ≤ maxFloor) (hgap : j ≤ maxGap) :
    (a^d * b^(maxFloor-d)) * (a^j * b^(maxGap-j)) =
      a^(d+j) * b^(maxFloor+maxGap-(d+j)) := by
  have h : maxFloor+maxGap-(d+j) = (maxFloor-d)+(maxGap-j) := by omega
  rw [h, Nat.pow_add, Nat.pow_add]
  ac_rfl

#print axioms cubic_local_optimum
#print axioms two_shore_deficits
#print axioms sector_and_local_ticket
end PlanarCutEndpointSectors
