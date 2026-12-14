import Mathlib.Tactic

namespace SeparatingWrongDemandEvaluationPoints

/-- For an incorrect point y and the true point x, linear polynomials
    vanishing at y span the whole symbol at x, even after multiplying
    by any fixed nonzero scalar. A proper old space cannot absorb it. -/
theorem wrongPoint {E : Type*} [Field E] {x y c : E} (line : Set E)
    (proper : ∃ z, z ∉ line)
    (fits : ∀ a b : E, a*y+b=0 → c*(a*x+b) ∈ line)
    (h : x ≠ y) : c = 0 := by
  by_contra hc
  obtain ⟨z, hz⟩ := proper
  let a := z / (c*(x-y))
  have member := fits a (-(a*y)) (add_neg_cancel _)
  have same : c*(a*x + -(a*y)) = z := by
    calc
      _ = a*(c*(x-y)) := by ring
      _ = z := div_mul_cancel₀ z (mul_ne_zero hc (sub_ne_zero.mpr h))
  rw [same] at member
  exact hz member

/-- It suffices to see one true nonzero upper component at one anchor.
    All the local lower contaminants disappear under this projection. -/
theorem uniquePoint {E : Type*} [Field E] {x y c : E} (line : Set E)
    (proper : ∃ z, z ∉ line)
    (fits : ∀ a b : E, a*y+b=0 → c*(a*x+b) ∈ line)
    (visible : ∃ z, c*z ≠ 0) : x = y := by
  by_contra bad
  obtain ⟨z, hz⟩ := visible
  exact hz (by rw [wrongPoint line proper fits bad, zero_mul])

/-- Enough old-zero points remain for a disjoint second shortening. -/
theorem available {d K t n : ℕ} (dmin : 66 ≤ d)
    (upper : 100*K < 256*d) (anchors : t ≤ 12)
    (given : 127*d ≤ n) :
    2*(K-3)+t ≤ n ∧ K-3+t+1 ≤ 8*d := by omega

#print axioms wrongPoint
#print axioms uniquePoint
#print axioms available
end SeparatingWrongDemandEvaluationPoints
