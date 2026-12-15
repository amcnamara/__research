import Std

namespace FiveConditionalRows

/-- The five pair entries have been cleared of denominators. The other
    twenty-two nonnegative weighted terms are grouped in the remainder. -/
theorem impossible (p17 p66 p71 p100 p111 rest : Nat)
    (dual : 2*p17 + 2*p66 + 8*p71 + 5*p100 + 2*p111 + rest = 0)
    (z : Nat → Int)
    (s17 : p17 = 0 → z 17 = 0) (s66 : p66 = 0 → z 66 = 0)
    (s71 : p71 = 0 → z 71 = 0) (s100 : p100 = 0 → z 100 = 0)
    (s111 : p111 = 0 → z 111 = 0)
    (r15 : z 15 + z 63 + z 111 = 1)
    (r23 : z 23 + z 71 + z 119 = 1)
    (r64 : z 16 + z 66 + z 119 = 1)
    (r70 : z 23 + z 63 + z 100 = 1)
    (r101 : z 15 + z 16 + z 17 = 1) : False := by
  have e : 2 * (z 15 + z 63 + z 23 + z 119 + z 16) = 5 := by omega
  omega

#print axioms impossible

end FiveConditionalRows
