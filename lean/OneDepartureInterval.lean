import Std

/-! Scaled mass accounting for partial signed totals. Every inequality here
    permits error. D is a common denominator for the rational trial, and e
    bounds one accumulated rounding loss. No integrality of sites is assumed. -/
namespace OneDeparture

/-- H is the incoming mass at the root and F the outgoing mass.
M sums the movers of the selected signs (including a root sign when r=1).
Z is the measured sum after a possible downward shift by B. K is the
scaled baseline mass over the selected groups. -/
theorem endpoint (D e F H M K Z B : Int) (r : Bool)
    (outbound : F ≤ D + e)
    (capacity : 30*D - F + H ≤ 43*D + e)
    (included : M ≤ H + (if r then F else 0) + e)
    (kept : K - M - B ≤ Z + e) (pos : 0 ≤ e) :
    K - B - (if r then 15*D else 14*D) ≤ Z + 5*e := by
  cases r <;> simp_all <;> omega

theorem roundDown (lo w D E : Int) (pos : 0 < D)
    (hyp : lo*D ≤ w*D + E) (small : E < D) : lo ≤ w := by
  suffices ¬ w+1 ≤ lo by omega
  intro hl
  have h := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt pos)
  rw [Int.add_mul, Int.one_mul] at h
  omega

/-- The conditional intervals after shifting by multiples of fifteen.
In the last case there is no unshifted compatible residue. -/
theorem outsideRoot (w k p q z : Int)
    (lo : k - 14 - 15*q ≤ w) (hi : w ≤ k + 14 + 15*p)
    (residue : w = k + 15*z) : -q ≤ z ∧ z ≤ p := by omega

theorem throughRoot (w k p q z : Int)
    (lo : k - 15 - 15*q ≤ w) (hi : w ≤ k + 28 + 15*p)
    (residue : w = k - 1 + 15*z) : -q ≤ z ∧ z ≤ p+1 := by omega

theorem allSame (w k p q z : Int)
    (lo : k - 15*q ≤ w) (hi : w ≤ k + 13 + 15*p)
    (residue : w = k - 1 + 15*z) : 1-q ≤ z ∧ z ≤ p := by omega

/-- At one site, changing the coefficient of a signed direction by 15*t
costs at least thirteen surplus appearances per unit. -/
theorem surplus (a b t cost : Int) (small : -1 ≤ b ∧ b ≤ 1)
    (lift : a = b + 15*t) (nonneg : 0 ≤ cost)
    (positive : a ≤ cost+1) (negative : -a ≤ cost+1) :
    13*t ≤ cost ∧ -13*t ≤ cost := by omega

theorem doubled (together single weighted : Int)
    (near : 29 ≤ together) (own : 1 ≤ single)
    (calcValue : weighted = together + single) : weighted ≠ 29 := by omega

#print axioms endpoint
#print axioms roundDown
#print axioms outsideRoot
#print axioms throughRoot
#print axioms allSame
#print axioms surplus
#print axioms doubled
end OneDeparture
