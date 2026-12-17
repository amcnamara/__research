import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace ClippingTheSignedProbePath
variable {I : Type*} [Fintype I]

/-- Bound any subproduct chosen after the path, even when the
ratios outside the chosen set need not be large. -/
theorem price (x : I → ℝ) (s : Finset I) (H : ℝ)
    (nn : ∀ i, 0 ≤ x i) (cost : (∏ i, max (x i) 1) ≤ H) :
    (∏ i ∈ s, x i) ≤ H := by
  refine le_trans ?_ cost
  have h : (∏ i ∈ s, x i) ≤ ∏ i ∈ s, max (x i) 1 :=
    prod_le_prod (fun i _ => nn i) (fun i _ => le_max_left _ _)
  classical
  have extra : 1 ≤ ∏ i ∈ sᶜ, max (x i) 1 := by
    have h1 : (∏ _i ∈ sᶜ, (1:ℝ)) ≤ ∏ i ∈ sᶜ, max (x i) 1 :=
      prod_le_prod (fun _ _ => zero_le_one) (fun i _ => le_max_right _ _)
    simpa using h1
  rw [← prod_mul_prod_compl s]
  exact h.trans (le_mul_of_one_le_right (prod_nonneg (fun i _ =>
        (nn i).trans (le_max_left (x i) 1))) extra)

/-- Clip only the two local *restricted* path masses. Each may be
much smaller than the probability of the proposed transitions. -/
theorem clip (r b p q K : ℝ)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ K) :
    min r (K*p) * min b (K*q) ≤ K^2*(p*q) ∧
    (r ≤ K*p → b ≤ K*q → min r (K*p)*min b (K*q) = r*b) := by
  constructor
  · have h := mul_le_mul (min_le_right r (K*p)) (min_le_right b (K*q))
      (le_min hb (mul_nonneg hk hq)) (mul_nonneg hk hp)
    nlinarith
  · intro a c
    rw [min_eq_left a, min_eq_left c]

#print axioms price
#print axioms clip
end ClippingTheSignedProbePath
