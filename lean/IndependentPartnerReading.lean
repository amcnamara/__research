import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- The vector on the first side stays fixed even after conditioning on the
   second tag. Marginal independence alone does not justify this hypothesis. -/
namespace IndependentPartnerReading
open Finset

theorem bound {T V : Type*} [Fintype T] [Fintype V]
    (a : T → ℝ) (b : V → T → ℝ) (Q : T → V → ℝ)
    (ha : ∑ t, (a t)^2 ≤ 1) (hb : ∀ v, ∑ t, (b v t)^2 ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) (rows : ∀ t, ∑ v, (Q t v)^2 = q) :
    (∑ v, ∑ t, a t * Q t v * b v t)^2 ≤ (Fintype.card V : ℝ) * q := by
  let f := fun v => ∑ t, a t * Q t v * b v t
  have cs : (∑ v, f v)^2 ≤ (Fintype.card V : ℝ) * ∑ v, (f v)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    ∑ v, (f v)^2 ≤ ∑ v, ∑ t, (a t * Q t v)^2 := by
      apply sum_le_sum
      intro v _
      refine (sum_mul_sq_le_sq_mul_sq univ (fun t => a t * Q t v) (b v)).trans ?_
      exact mul_le_of_le_one_right (sum_nonneg fun t _ => sq_nonneg _) (hb v)
    _ = (∑ t, (a t)^2) * q := by
      rw [sum_comm]
      simp only [mul_pow, ← mul_sum, rows, sum_mul]
    _ ≤ q := mul_le_of_le_one_left hq ha

theorem strict {m θ : ℝ} (hm : 1 < m) (h : 1 < m*θ) (ht : θ < 1) :
    θ^2 + (1-θ)^2 / (m-1) < θ := by
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (sub_pos.mpr hm)]
  nlinarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]

#print axioms bound
#print axioms strict
end IndependentPartnerReading
