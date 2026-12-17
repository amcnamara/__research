import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Large correlations against a fixed response history. The signs of the
test vectors have already been chosen to orient the correlations.
-/
namespace SeparatedMeasuredSigns

open Finset

variable {I X : Type*} [Fintype I] [Fintype X]

theorem list_bound (v : I → X → ℝ) (f : X → ℝ) (T E c F : ℝ)
    (hc : 0 ≤ c) (hE : 0 ≤ E)
    (norm : ∑ x, f x ^ 2 ≤ F)
    (diag : ∀ i, ∑ x, v i x ^ 2 ≤ T)
    (sep : ∀ i j, i ≠ j → ∑ x, v i x * v j x ≤ E)
    (heavy : ∀ i, c ≤ ∑ x, f x * v i x) :
    (Fintype.card I : ℝ)^2 * (c^2 - F*E) ≤ F * Fintype.card I * T := by
  classical
  let r := (Fintype.card I : ℝ)
  let s (x : X) := ∑ i, v i x
  have scalar : r*c ≤ ∑ x, f x * s x := by
    simp only [s, mul_sum]
    rw [sum_comm]
    simpa [r] using (sum_le_sum (s := univ) fun i _ => heavy i)
  have entry (i j : I) : ∑ x, v i x * v j x ≤ E + if i = j then T else 0 := by
    by_cases h : i = j
    · subst j
      simpa [sq] using ((diag i).trans (le_add_of_nonneg_left hE))
    · simpa [h] using sep i j h
  have bound : ∑ x, s x ^ 2 ≤ r*(r*E+T) := by
    calc
      _ = ∑ i, ∑ j, ∑ x, v i x * v j x := by
        simp_rw [s, sq, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ i, ∑ j, (E + if i = j then T else 0) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => entry i j
      _ = _ := by simp [r, sum_add_distrib]
  have hF := le_trans (sum_nonneg fun _ _ => sq_nonneg _) norm
  have h : (r*c)^2 ≤ F * (r*(r*E+T)) := by
    calc
      _ ≤ (∑ x, f x * s x)^2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hc) scalar _
      _ ≤ _ := (sum_mul_sq_le_sq_mul_sq univ f s).trans
        (mul_le_mul norm bound (sum_nonneg fun _ _ => sq_nonneg _) hF)
  change r^2 * (c^2-F*E) ≤ F*r*T
  linarith

#print axioms list_bound

end SeparatedMeasuredSigns
