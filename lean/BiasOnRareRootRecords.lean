import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BiasOnRareRootRecords
open Finset Real

/-- The reference is the product of the marginals. Prices in this lemma
use natural logarithms, and can vary between positive tail levels. -/
theorem pay (I : Type*) [Fintype I] (q d w : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hd : ∀ i, 0 ≤ d i)
    (mq : ∑ i, q i = 1) (md : ∑ i, q i * d i = 1)
    (hw : ∀ i, w i = 0 ∨ (1 ≤ d i ∧ w i ≤ log (d i) - 1)) :
    ∑ i, q i * ((d i - 1) * w i) ≤ ∑ i, q i * d i * log (d i) := by
  have ht (i : I) : (d i - 1) * w i ≤ d i * log (d i) + (1 - d i) := by
    rcases hw i with e|⟨a,b⟩
    · rw [e,mul_zero]
      rcases (hd i).eq_or_lt with h|h
      · simp [← h]
      have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
      rw [log_inv,mul_sub,mul_inv_cancel₀ h.ne',mul_one] at u
      linarith
    · have e := log_nonneg a
      nlinarith only [e,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr a)]
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (ht i) (hq i)
  simp_rw [mul_add,mul_sub,mul_one,← mul_assoc] at e
  rw [sum_add_distrib,sum_sub_distrib,mq,md,sub_self,add_zero] at e
  simpa only [mul_sub,mul_one,← mul_assoc] using e

/-- Conditional on the retained records, the centered gain from an
arbitrary rule with R answers cannot exceed twice its Gini impurity. -/
theorem covariance (q y total : ℝ) (h : 0 ≤ q) (h' : q ≤ 1)
    (a : -q ≤ y) (b : total - y ≤ 1 - q) :
    q * total - y ≤ 2*q*(1-q) := by
  nlinarith only [mul_le_mul_of_nonneg_left b h,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h')]

/-- For the optimal centered response, charge both the probability of
a negative sign in the chosen coordinate, and the unused mass there. -/
theorem nonnegative (I : Type*) [Fintype I] (p q z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (hm : ∀ i, z i ≤ q i) (hn : ∀ i, z i ≤ p i)
    (hq : ∑ i, q i = 1) (a b : ℝ) (ha : 0 ≤ a)
    (hcard : (Fintype.card I : ℝ) = a + 1)
    (hb : ∑ i, z i = b)
    (i₀ : I) (hi : ∀ i, z i₀ ≤ z i)
    (h : 2*b ≤ 1) (hr : 2 ≤ a) :
    b^2 ≤ a * ∑ i, q i * p i := by
  classical
  let f := fun i => z i - z i₀
  have aux (i : I) : (z i - z i₀)^2 + 2*z i₀*z i - z i₀^2 +
      (q i - z i)*z i₀ ≤ q i*p i := by
    nlinarith only [mul_le_mul_of_nonneg_left (hn i) ((hz i).trans (hm i)),
      mul_le_mul_of_nonneg_left (hi i) (sub_nonneg.mpr (hm i))]
  have l := sum_le_sum (s := univ) fun i _ => aux i
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_sub_distrib,hb,hq,hcard] at l
  have c (i : I) : 0 ≤ (a*f i - (b-(a+1)*z i₀))^2 := sq_nonneg _
  have s : ∑ i, f i = b - (a+1)*z i₀ := by
    simp [f,sum_sub_distrib,hb,hcard]
  have vanish : f i₀ = 0 := sub_self _
  have e : 0 ≤ ∑ i ∈ univ.erase i₀, (a * f i - (b-(a+1)*z i₀))^2 :=
    sum_nonneg fun _ _ => c _
  have step : (b - (a+1) * z i₀)^2 ≤ a * ∑ i, f i ^ 2 := by
    have key : ∀ x : ℝ, (a*x - (b-(a+1)*z i₀))^2 =
        a^2*x^2 - 2*a*(b-(a+1)*z i₀)*x + (b-(a+1)*z i₀)^2 := by
      intro x
      ring
    rw [sum_erase_eq_sub (mem_univ i₀),vanish, mul_zero, zero_sub, neg_sq] at e
    simp_rw [key] at e
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,s,
      sum_const,card_univ,nsmul_eq_mul,hcard] at e
    exact le_of_mul_le_mul_left (by linarith) (show 0 < a by linarith)
  change (b-(a+1)*z i₀)^2 ≤ a * ∑ i, (z i-z i₀)^2 at step
  have non : 0 ≤ ∑ i, z i := sum_nonneg fun i _ => hz i
  rw [hb] at non
  have extra : 0 ≤ a * (1 - b) - 2*b := by nlinarith
  nlinarith only [step, mul_le_mul_of_nonneg_left l ha,
    mul_nonneg (hz i₀) (show 0 ≤ a*(1-b)-2*b by exact extra),
    sq_nonneg (z i₀), mul_nonneg ha (sq_nonneg (z i₀)),
    mul_nonneg (hz i₀) (sub_nonneg.mpr h)]

/-- Explicitly charge a decoy which happens to be the right root. -/
theorem decoy (q t u j : ℝ) :
    (1-q-t)*u + (q+t*j)*((1+u)/2) + t*(1-j)*(u/2)
      = u + (q*(1-u)+t*(j-u))/2 := by ring

#print axioms pay
#print axioms covariance
#print axioms nonnegative
#print axioms decoy
end BiasOnRareRootRecords
