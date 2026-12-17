import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- In a history, each tracked center survives with probability h.
   Future charges a on the survivors may be chosen for this history.
   The product bound is valid before learning any additional signs. -/
namespace ThreeAdaptiveFailureLists
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def factor (p : ℚ) := 1 - p/2

theorem step (p h a : I → ℚ)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (ha : ∀ i, a i ≤ 1)
    (hp : ∀ i, p i ≤ h i * a i) :
    (∑ s : I → Bool,
       (∏ i, if s i then h i else 1 - h i) *
       (∏ i, if s i then factor (a i) else 1)) ≤
    ∏ i, factor (p i) := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (if b then h i else 1 - h i) * (if b then factor (a i) else 1))]
  apply prod_le_prod
  · intro i _
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_one]
    have hn : 0 ≤ factor (a i) := by unfold factor; linarith [ha i]
    exact add_nonneg (mul_nonneg (hh i).1 hn) (sub_nonneg.mpr (hh i).2)
  · intro i _
    simp [Fintype.sum_bool, factor]
    linarith [hp i]

theorem probe (p w : ℚ) (hp : p ≤ 1) (hw : 0 ≤ w) :
    w ≤ 2 * (factor p * w) := by
  unfold factor
  linarith [mul_le_mul_of_nonneg_right hp hw]

theorem shells (d e k : ℚ) (hd : 0 < d) (he : 0 < e)
    (hk : (1/2:ℚ)^4 ≤ k) :
    (6561/16777216 : ℚ) ≤
      ((3/4)^8 * d) * (k * e / d) * ((1/4)^2 / e) := by
  rw [mul_assoc, div_mul_div_comm, mul_div_assoc', le_div_iff₀ (mul_pos hd he)]
  linarith [mul_le_mul_of_nonneg_right hk (mul_pos hd he).le]

#print axioms step
#print axioms probe
#print axioms shells
end ThreeAdaptiveFailureLists
