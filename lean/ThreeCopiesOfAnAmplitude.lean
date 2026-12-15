import Mathlib.Tactic

/- Loss terms when the negative eigenspace of a permutation has one
   coordinate and the positive eigenspace has three. -/
namespace ThreeCopiesOfAnAmplitude

theorem exact (u v b : ℝ) (h : 0 < b) :
    (u^2/b + b*v^2)/2 - u*v = (u-b*v)^2/(2*b) := by
  field_simp
  ring

/-- A half-chord to either nonreal cube root has length 1/2. -/
theorem missed (u v b : ℝ) (h : 3/4 ≤ b) :
    (1-b)*u^2/(2*b) ≤ (u^2/b + b*v^2)/2 - u*v/2 := by
  have hb : 0 < b := by linarith
  have step : (u^2/b + b*v^2)/2 - u*v/2 =
      (u^2+b^2*v^2-b*u*v)/(2*b) := by
    field_simp
    ring
  rw [step]
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*b)).mpr
  nlinarith only [sq_nonneg (u-2*b*v), mul_le_mul_of_nonneg_right h (sq_nonneg u)]

/-- The cheapest k slots among the triples cost at most the rate used
    for a missing target at every threshold still inside the top k. -/
theorem threshold (z v b : ℝ) (h : z ≤ v) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (ht : b ≤ 1) :
    max (z-b*v) 0 ≤ (1-b)*z := by
  exact max_le (by nlinarith only [mul_le_mul_of_nonneg_left h hb])
    (mul_nonneg (sub_nonneg.mpr ht) hz)

/-- Bound the cost of pairing adjacent odd remainders. -/
theorem adjacent (u v : ℝ) (h : v ≤ u) (hv : 0 ≤ v) :
    (u-v)^2 ≤ u^2-v^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left h hv]

/-- Iteration of a monotone upper estimate with a nonnegative inverse. -/
theorem inverse {ι : Type*} [Fintype ι] (B : ι → ι → ℝ) (x e : ι → ℝ)
    (pos : ∀ i j, 0 ≤ B i j)
    (inf : ∀ i, x i = ∑ j, B i j * e j) :
    ∀ i, x i ≤ ∑ j, B i j * max (e j) 0 := by
  intro i
  rw [inf i]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (pos i j)

end ThreeCopiesOfAnAmplitude
