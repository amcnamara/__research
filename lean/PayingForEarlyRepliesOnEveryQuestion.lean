import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EarlyAnswers

open Finset

variable {X H L I : Type*} [Fintype X] [Fintype H] [Fintype L]
  [DecidableEq L] [Fintype I]

/-- Each index is an ordered pair of distinct seeds in the same final
    cell. Its label is the difference of the two old words. -/
theorem variance (label : X → L) (c : X → ℝ) (z : H → L → ℝ) {B : ℝ}
    (orth : ∀ l l', ∑ h, z h l * z h l' =
      if l = l' then (Fintype.card H : ℝ) else 0)
    (bound : ∀ l, (#{x | label x = l} : ℝ) ≤ B) :
    ∑ h, (∑ x, c x * z h (label x)) ^ 2 ≤
      Fintype.card H * (B * ∑ x, c x ^ 2) := by
  let a (l : L) := ∑ x with label x = l, c x
  have eq (h : H) : ∑ x, c x * z h (label x) = ∑ l, a l * z h l := by
    rw [← sum_fiberwise univ label]
    refine sum_congr rfl fun l _ => ?_
    unfold a
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have isom : ∑ h, (∑ l, a l * z h l) ^ 2 =
      Fintype.card H * ∑ l, a l ^ 2 := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    have prod (t : L) : ∑ h, a t * z h t * (a l * z h l) =
        a t * a l * (if t = l then (Fintype.card H : ℝ) else 0) := by
      rw [← orth, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [prod]
    simp [mul_ite, mul_comm]
  simp_rw [eq]
  rw [isom, ← sum_fiberwise univ label (fun x => c x ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have t := sum_mul_sq_le_sq_mul_sq {x | label x = l} (fun _ => (1 : ℝ)) c
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at t
  exact t.trans (mul_le_mul_of_nonneg_right (bound l) (by positivity))

/-- A realized exterior selects at most A prefix cells, even though
    their dummy question strings can differ. No independence of this
    selection from the exterior is required. -/
theorem selection (S : H → Finset I) (v : H → I → ℝ) {A : ℝ}
    (small : ∀ h, ((S h).card : ℝ) ≤ A) :
    ∑ h, (∑ i ∈ S h, |v h i|) ^ 2 ≤ A * ∑ i, ∑ h, v h i ^ 2 := by
  rw [sum_comm (f := fun i h => v h i ^ 2), mul_sum]
  refine sum_le_sum fun h _ => ?_
  have t := sum_mul_sq_le_sq_mul_sq (S h) (fun _ => (1 : ℝ)) (fun i => |v h i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at t
  apply t.trans
  exact mul_le_mul (small h) (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => sq_nonneg _)) (by positivity)
      (le_trans (by positivity) (small h))

#print axioms variance
#print axioms selection

end EarlyAnswers
