import Mathlib

namespace SwapsWithAStoredImage

/-- A single pair of permutations, with h the indicator of agreeing
at the hidden address. Active and bypass overlaps are kept separately. -/
theorem dropIdentity (g q p u h : ℝ) (n : ℕ) :
    g^(n+1) - ((q - u*p)*g^n/2 + (g - h*u*p)*g^n/2) =
      g^n/2*(u*p*(1+h) - (q-g)) := by
  ring

theorem history (g p : ℝ) (n : ℕ) (g0 : 0 ≤ g)
    (gap : 1-g ≤ 3*p) (cost : n*p ≤ 1/4) :
    1/4 ≤ g^n := by
  have t := one_add_mul_le_pow (show -2 ≤ g-1 by linarith) n
  rw [show 1 + (g-1) = g by ring] at t
  linarith only [t, mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) n), cost]

/-- Pointwise lower bound before taking the average over the swaps. -/
theorem visible (g q p u h : ℝ) (n : ℕ) (p0 : 0 ≤ p) (g0 : 0 ≤ g)
    (g1 : 1-g ≤ 3*p) (gap : q-g ≤ 2*p) (h0 : 0 ≤ h)
    (cost : n*p ≤ 1/4) (u0 : 4 ≤ u) :
    u*p/16 ≤ g^(n+1) - ((q - u*p)*g^n/2 + (g - h*u*p)*g^n/2) := by
  rw [dropIdentity]
  have up := mul_nonneg (show 0 ≤ u by linarith) p0
  have b : u*p/2 ≤ u*p*(1+h) - (q-g) := by
    linarith only [mul_le_mul_of_nonneg_right u0 p0, mul_nonneg up h0, gap]
  linarith only [mul_le_mul (div_le_div_of_nonneg_right (history g p n g0 g1 cost)
    (show (0 : ℝ) ≤ 2 by norm_num)) b (by exact div_nonneg up (by norm_num))
    (by positivity : 0 ≤ g^n/2)]

/-- Summing over the earlier slots must use the same two permutations. -/
theorem earlier (g : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, g^t*(1-g) = 1-g^k := by
  rw [← Finset.sum_mul]
  linear_combination -(geom_sum_mul g k)

#print axioms dropIdentity
#print axioms history
#print axioms visible
#print axioms earlier
end SwapsWithAStoredImage
