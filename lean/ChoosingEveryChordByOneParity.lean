import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace ChoosingEveryChordByOneParity

variable {ι : Type} [Fintype ι]

theorem cross (x y : ι → ℚ) (u v : ℚ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : ∑ i, (x i)^2 ≤ u^2)
    (hy : ∑ i, (y i)^2 ≤ v^2) :
    ∑ i, x i * y i ≤ u*v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have bound := mul_le_mul hx hy
    (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (sq_nonneg u)
  by_contra! k
  nlinarith [mul_pos (sub_pos.mpr k) (add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt (mul_nonneg hu hv) k) (mul_nonneg hu hv))]

/-- A rounded row and the degree envelope controlling it. -/
theorem row (x w b : ι → ℚ) (u : ℚ)
    (hu : 0 ≤ u)
    (hx : ∑ i, (x i)^2 ≤ u^2)
    (hw : ∑ i, (w i)^2 ≤ 4)
    (hb : ∀ i, (16*b i)^2 ≤ (x i + u*w i)^2) :
    256*(∑ i, (b i)^2) ≤ 9*u^2 := by
  have h := cross x w u 2 hu (by decide) hx (by linarith)
  have t : (256:ℚ)*(∑ i, (b i)^2) ≤
      ∑ i, ((x i)^2 + (2*u)*(x i*w i) + u^2*(w i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by linarith [hb i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at t
  linarith [mul_le_mul_of_nonneg_left h hu, mul_le_mul_of_nonneg_left hw (sq_nonneg u)]

/-- The sum over triangle completions pays back less than the reserve
    in the linear term, even on pairs absent from the sample. -/
theorem charge (x y : ι → ℚ) (u v a b : ℚ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 256 * (∑ i, (x i)^2) ≤ 9*u^2)
    (hy : 256 * (∑ i, (y i)^2) ≤ 9*v^2)
    (hb : a + u*v ≤ 16*b) :
    16 * (b - ∑ i, x i * y i) ≥ a := by
  have h := cross x y (3*u/16) (3*v/16)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith [mul_nonneg hu hv]

#print axioms cross
#print axioms row
#print axioms charge
end ChoosingEveryChordByOneParity
