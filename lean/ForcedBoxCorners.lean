import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ForcedBoxCorners

/-- Clear denominators in one reflection of the box average. The row
    functions are sums of the two products on opposite faces. -/
theorem reflect {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i)^2 ≤
    (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s a b

/-- The second reflection gives the product of four pure-corner moments. -/
theorem lift (m a b A B C D : ℝ) (first : m^2 ≤ a*b)
    (left : a^2 ≤ A*B) (right : b^2 ≤ C*D) :
    m^4 ≤ A*B*(C*D) := by
  calc
    m^4 = m^2*m^2 := by ring
    _ ≤ a*b*(a*b) := mul_self_le_mul_self (sq_nonneg _) first
    _ = a^2*b^2 := by ring
    _ ≤ A*B*(C*D) := mul_le_mul left right (sq_nonneg _) ((sq_nonneg _).trans left)

/-- For a uniform affine plane the only term depending on four simultaneous
    omissions has negative coefficient. The force price is bounded at the
    original density, allowing the same density for points and lines. -/
theorem plane (x z : ℝ) (hz : x^4 ≤ z) :
    2*(((1+x)/2)^4+(z-x^4)/16-z) ≤ 2*(((1+x)/2)^4-x^4) := by
  linarith

#print axioms reflect
#print axioms lift
#print axioms plane
end ForcedBoxCorners
