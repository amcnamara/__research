import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LateCubicParity
open Finset
variable {K : Type*} [Field K] [CharP K 2]

/-- If the left totals differ, only two right totals can close the rectangle. -/
theorem options {a b c d : K} (ne : c ≠ a)
    (zero : (a+b)^3 + (a+d)^3 + (c+b)^3 + (c+d)^3 = 0) :
    d = b ∨ d = a + c + b := by
  have three : (3 : K) = 1 := by
    calc
      _ = 2 + (1 : K) := by ring
      _ = _ := by rw [CharTwo.two_eq_zero, zero_add]
  have fac : (c-a) * (d-b) * (a+c+b-d) = 0 := by
    calc
      _ = 3 * ((c-a) * (d-b) * (a+c+b+d)) := by
        rw [three, one_mul, CharTwo.sub_eq_add (a+c+b)]
      _ = (a+b)^3 - (a+d)^3 - (c+b)^3 + (c+d)^3 := by ring
      _ = 0 := by simp only [CharTwo.sub_eq_add]; exact zero
  rcases mul_eq_zero.mp fac with t|t
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne)))
  exact Or.inr (sub_eq_zero.mp t).symm

variable [Fintype K] [DecidableEq K]

/-- Summation is over subprobabilities, so both sides may already have
    discarded heavy totals and restricted the crossing information. -/
theorem rectangle (u v : K → ℝ) {ε : ℝ} (ep : 0 ≤ ε)
    (up : ∀ i, 0 ≤ u i) (vp : ∀ i, 0 ≤ v i)
    (um : ∑ i, u i ≤ 1) (vm : ∑ i, v i ≤ 1)
    (ub : ∀ i, u i ≤ ε) (vb : ∀ i, v i ≤ ε) :
    (∑ a, u a * ∑ b, v b * ∑ c, u c * ∑ d,
       if (a+b)^3 + (a+d)^3 + (c+b)^3 + (c+d)^3 = 0 then v d else 0)
      ≤ 3 * ε := by
  have scale (f g : K → ℝ) (p : ∀ x, 0 ≤ f x) (budget : ∑ x, f x ≤ 1)
      (le : ∀ x, g x ≤ 3 * ε) : ∑ x, f x * g x ≤ 3 * ε := by
    calc
      _ ≤ ∑ x, f x * (3 * ε) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (p i)
      _ ≤ _ := by rw [← sum_mul]; nlinarith
  refine scale u _ up um fun a => scale v _ vp vm fun b => ?_
  calc
    _ ≤ ∑ c, u c * ((if c = a then (1 : ℝ) else 0) + 2 * ε) := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (up c)
      by_cases hc : c = a
      · rw [if_pos hc]
        refine le_trans ?_ (show (1:ℝ) ≤ 1 + 2 * ε by linarith)
        exact le_trans (sum_le_sum fun d _ => by split <;> first | exact le_rfl | exact vp d) vm
      rw [if_neg hc, zero_add]
      calc
        _ ≤ ∑ d, ((if d = b then v d else 0) + (if d = a+c+b then v d else 0)) := by
          refine sum_le_sum fun d _ => ?_
          split
          next z =>
            rcases options hc z with eq|eq
            · rw [if_pos eq]
              exact le_add_of_nonneg_right (by split <;> first | exact vp d | exact le_rfl)
            · rw [if_pos eq]
              exact le_add_of_nonneg_left (by split <;> first | exact vp d | exact le_rfl)
          next =>
            exact add_nonneg (by split <;> first | exact vp d | exact le_rfl)
              (by split <;> first | exact vp d | exact le_rfl)
        _ ≤ _ := by
          simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
          linarith [vb b, vb (a+c+b)]
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, if_true, ← sum_mul]
      nlinarith [ub a]

#print axioms LateCubicParity.options
#print axioms LateCubicParity.rectangle
end LateCubicParity
