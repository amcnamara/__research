import Std

namespace EndingGroupBesideMarker

/-- A term ending in a forty-position chunk contributes at least three sites
    of its own, while a following term contributes a multiple of five. -/
theorem terminal (j k : Nat)
    (lo : 40*k < 135*(j+1)) (hi : 135*(j+1) ≤ 40*(k+1)) :
    40*k + 5 ≤ 135*(j+1) ∧ (135*(j+1) - 40*k - 2)%5 = 3 ∧
    (40*(k+1) - 135*(j+1))%5 = 0 := by
  omega

/-- A repeated same-sign group contributes both pieces. A final packet
    contributes no second piece. Both cases preserve the marker residue. -/
theorem identify (own next : Nat) (same candidate : Bool)
    (a : own%5=3) (b : next%5=0) :
    ((if candidate then own else 0) +
      (if candidate = same then next else 0))%5=3 ↔ candidate = true := by
  cases same <;> cases candidate <;> simp <;> omega

/-- Complementing all 133 terms alongside the marker preserves the uniform
    solution to the aligned trial, in either polarity of the coefficient. -/
theorem aligned (bit : Nat) (h : bit ≤ 1) :
    133 - (60+13*bit) = 60+13*(1-bit) ∧
    (60+13*bit+bit+bit)%15 = 0 ∧
    (135-(60+13*bit+bit+bit))%15 = 0 := by
  omega

#print axioms terminal
#print axioms identify
#print axioms aligned

end EndingGroupBesideMarker
