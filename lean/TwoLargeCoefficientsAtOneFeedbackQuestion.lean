import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! List energy for one preselected set, with no orthonormality or
absolute-value choice in the list. Coefficients may have opposite signs. -/

namespace OneOldAnswer

open Finset

variable {I X : Type*} [Fintype X] [Fintype I] [DecidableEq I]

theorem energy (v : I → X → ℚ) (w : X → ℚ) (c : I → ℚ) (a n : ℚ)
    (hn : 0 < n) (ha : 0 ≤ a) (target : ∑ x, w x ^ 2 ≤ n)
    (reading : ∀ i, ∑ x, v i x * w x = n * c i)
    (diag : ∀ i, ∑ x, v i x * v i x = n)
    (off : ∀ i j, i ≠ j → |∑ x, v i x * v j x| ≤ n * a^2 / 4)
    (large : ∀ i, a ≤ |c i|) :
    ∑ i, c i ^ 2 ≤ 4/3 := by
  let S := ∑ i, c i ^ 2
  let u := fun x => ∑ i, c i * v i x
  have inner : ∑ x, u x * w x = n * S := by
    simp only [u, S, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [mul_assoc, ← mul_sum, reading]
    ring
  have gram : ∀ i j, c i * c j * (∑ x, v i x * v j x) ≤
      (if i=j then n * c i ^ 2 else 0) + n * c i ^ 2 * c j ^ 2 / 4 := by
    intro i j
    by_cases h : i=j
    · subst j
      rw [if_pos rfl,diag]
      nlinarith only [mul_nonneg hn.le (sq_nonneg (c i ^ 2))]
    rw [if_neg h,zero_add]
    have t : a^2 ≤ |c i * c j| := by
      rw [sq,abs_mul]
      exact mul_le_mul (large i) (large j) ha (abs_nonneg _)
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    calc
      _ ≤ |c i * c j| * (n * |c i * c j| / 4) :=
        mul_le_mul_of_nonneg_left ((off i j h).trans
          (by linarith only [mul_le_mul_of_nonneg_left t hn.le])) (abs_nonneg _)
      _ = n * |c i * c j|^2 / 4 := by ring
      _ = _ := by rw [sq_abs]; ring
  have norm : ∑ x, u x ^ 2 ≤ n * S + n * S * S / 4 := by
    have expand : ∑ x, u x ^ 2 =
        ∑ i, ∑ j, c i * c j * (∑ x, v i x * v j x) := by
      simp only [u,sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intros
      ring
    rw [expand]
    apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => gram i j)
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    simp only [S, div_eq_mul_inv, ← mul_sum, ← sum_mul]
    apply le_of_eq
    ring
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset X) u w
  rw [inner] at cs
  have h0 : 0 ≤ ∑ x, u x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (n*S)^2 ≤ (n*S + n*S*S/4)*n :=
    cs.trans ((mul_le_mul_of_nonneg_left target h0).trans
      (mul_le_mul_of_nonneg_right norm hn.le))
  change S ≤ 4/3
  apply le_of_not_gt
  intro he
  have hp : 0 < S*(S-4/3) := mul_pos (by linarith) (by linarith)
  nlinarith only [h1,mul_pos (mul_pos hn hn) hp]

#print axioms OneOldAnswer.energy

end OneOldAnswer
