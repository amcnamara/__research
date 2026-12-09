import Std

namespace PlanarPieceBoundaryEnergy

/-- Half-edges are counted at the boundary vertex which owns them. -/
theorem clean_deficit (n s e00 e01 e11 missing selectedMissing : Int)
    (allDegrees : 2*(e00+e01+e11) = 3*n-missing)
    (selectedDegrees : e01+2*e11 = 3*s-selectedMissing) :
    2*(e00+2*e11) = 6*(e11-s)+3*n-missing+2*selectedMissing := by
  omega

/-- The energy shift for complementing every spin in a single piece depends on
    its fixed ports, including all multiplicities of their outgoing edges. -/
theorem complement_energy (n s z both e00 e01 e11 missing selectedMissing : Int)
    (allDegrees : 2*(e00+e01+e11) = 3*n-missing)
    (selectedDegrees : e01+2*e11 = 3*s-selectedMissing) :
    -(n-s)-4*(z-both)+2*e00 =
      (-s-4*(s-both)+2*e11) + (2*n-missing-4*z) + 2*selectedMissing := by
  omega

/-- The same port offset cancels when bounding a minimizing spin pattern
    by the known feasible one in its boundary sector. -/
theorem equal_edge_budget (d trial clean cleanTrial delta deltaTrial lower offset : Int)
    (def1 : d = 3*clean+offset) (def2 : trial = 3*cleanTrial+offset)
    (minimum : clean+delta ≤ cleanTrial+deltaTrial) (low : lower ≤ delta) :
    d ≤ trial + 3*(deltaTrial-lower) := by
  omega

#print axioms clean_deficit
#print axioms complement_energy
#print axioms equal_edge_budget
end PlanarPieceBoundaryEnergy
