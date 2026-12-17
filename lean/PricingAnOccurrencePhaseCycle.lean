import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two inequalities for a cancellation test on a cycle of occurrence
phases. The relative entropy is taken on the positive coordinates of
the input distributions. Rounding on the same support keeps them positive. -/
namespace OccurrencePhaseCycle
open Finset Real

theorem rounding {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (mp : ∑ i, p i = 1) (mq : ∑ i, q i = 1) :
    ∑ i, q i * log (q i / p i) ≤ ∑ i, (q i - p i)^2 / p i := by
  have bound (i : I) :
      q i * log (q i / p i) ≤ (q i - p i)^2 / p i + (q i - p i) := by
    have pi := hp i
    refine (mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hq i) pi)) (hq i).le).trans ?_
    field_simp
    exact le_of_eq (by ring)
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rwa [sum_add_distrib,sum_sub_distrib,mq,mp,sub_self,add_zero] at h

theorem gain (d loss : ℝ) (hd : 1 < d) (hl : loss ≤ 1/(2*d)) :
    1 + 1/(2*(d-1)) ≤ d/(d-1) * exp (-loss) := by
  have hp : 0 < d := by linarith
  have h := add_le_add_left (neg_le_neg hl) (1 : ℝ)
  have e : 1-1/(2*d) ≤ exp (-loss) := by
    linarith only [h,add_one_le_exp (-loss)]
  have hm : 0 < d-1 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (div_pos hp hm).le)
  have h1 : 1/(2*(d-1))*(d-1) = (1:ℝ)/2 := by
    rw [← div_div, div_mul_cancel₀ _ hm.ne']
  have h2 : d*(1/(2*d)) = (1:ℝ)/2 := by
    rw [mul_comm, ← div_div, div_mul_cancel₀ _ hp.ne']
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, add_mul, one_mul, h1, mul_sub, mul_one, h2]
  linarith

#print axioms rounding
#print axioms gain
end OccurrencePhaseCycle
