import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Unnormalised second moments for unread tables.  The first lemma is for
one code at one proposed address, after freezing its untouched rows'
complement. The second is on the common seed space, after unfreezing.
-/
namespace UnreadAddressClauses

open Finset

variable {I U Z E : Type*} [Fintype I] [Fintype U] [Fintype Z] [Fintype E]

theorem weighted (a : I → ℝ) (r : U → I → ℝ) (V : ℝ)
    (small : ∀ i, a i ^ 2 ≤ 1)
    (diag : ∀ i, ∑ u, r u i ^ 2 ≤ V)
    (ortho : ∀ i j, i ≠ j → ∑ u, r u i * r u j = 0) :
    ∑ u, (∑ i, a i * r u i) ^ 2 ≤ Fintype.card I * V := by
  classical
  let w (u : U) (i : I) := a i * r u i
  have pair (i j : I) :
      ∑ u, w u i * w u j = a i * a j * ∑ u, r u i * r u j := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => mul_mul_mul_comm _ _ _ _
  calc
    _ = ∑ i, ∑ j, ∑ u, w u i * w u j := by
        change (∑ u, (∑ i, w u i) ^ 2) = _
        simp_rw [sq, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _i : I, V := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_eq_single i]
        · rw [pair, ← sq]
          simp_rw [← sq]
          exact le_trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
            (small i)) (diag i)
        · intro j _ hj
          rw [pair, ortho _ _ (Ne.symm hj), mul_zero]
        · simp
    _ = _ := by simp

theorem choose_after (g : E → U → Z → ℝ) (choice : U → E) (cost : ℝ)
    (per_code : ∀ e, ∑ u, ∑ z, g e u z ^ 2 ≤ cost) :
    ∑ u, (∑ z, |g (choice u) u z|) ^ 2 ≤
      Fintype.card Z * (Fintype.card E * cost) := by
  classical
  calc
    _ ≤ ∑ u, (Fintype.card Z : ℝ) * ∑ e, ∑ z, g e u z ^ 2 := by
        refine sum_le_sum fun u _ => ?_
        have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Z => (1 : ℝ))
          (fun z => |g (choice u) u z|)
        simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one,
          card_univ] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun e => ∑ z, g e u z ^ 2)
            (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ (choice u)))
          (Nat.cast_nonneg _))
    _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simpa using (sum_le_sum (s := univ) (fun e _ => per_code e))

#print axioms weighted
#print axioms choose_after

end UnreadAddressClauses
