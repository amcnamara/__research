import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/- The list in the second copy is reversed. Its size is j + 2a
   when j columns are paired across copies. -/
namespace HiddenRowGram

open Finset
open scoped ComplexInnerProductSpace ComplexConjugate

theorem reversal (j a : ℕ) :
    (j + 2 * a).choose 2 % 2 = (j.choose 2 + a) % 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show j + 2 * (a + 1) = (j + 2 * a + 1) + 1 by omega]
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ (j + 2 * a) 1]
    simp only [Nat.choose_one_right]
    change (j + 2*a + 1 + (j + 2*a + (j + 2*a).choose 2)) % 2 = _
    omega

variable {A B E : Type*} [Fintype A] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The contraction missing the A-input is on the left. After one
    Cauchy step the only remaining kernel is the right-hand Gram. -/
theorem fold (F : A → B → ℂ) (L : B → E) (R : A → B → E)
    (h : ∀ b, ‖L b‖ ≤ 1) :
    ‖∑ b, ∑ a, F a b * ⟪L b, R a b⟫‖ ^ 2 ≤
      (Fintype.card B : ℝ) * ∑ b,
      (∑ a, ∑ a', conj (F a b) * F a' b * ⟪R a b, R a' b⟫).re := by
  let v (b : B) := ∑ a, F a b • R a b
  have e (b : B) : (∑ a, F a b * ⟪L b, R a b⟫) = ⟪L b, v b⟫ := by
    simp only [v, inner_sum, inner_smul_right]
  have d (b : B) : (∑ a, ∑ a', conj (F a b) * F a' b *
      ⟪R a b, R a' b⟫).re = ‖v b‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    unfold v
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]
    rfl
  simp_rw [e, d]
  have hs : ‖∑ b, ⟪L b, v b⟫‖ ≤ ∑ b, ‖v b‖ :=
    (norm_sum_le _ _).trans <| sum_le_sum fun b _ =>
      (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (h b))
  apply (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : B => (1:ℝ)) (fun b => ‖v b‖)

/-- Each stage on 80l bits loses at most the Markov term below.
    The block thus loses at most 2^(-l) with p ≤ 2^l stages. -/
theorem budget {p l : ℕ} (hp : p ≤ 2^l) :
    (p : ℝ) * ((2:ℝ)^(10*l) * (9/10:ℝ)^(80*l)) * 2^l ≤ 1 := by
  have hn : (p:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast hp
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ (2:ℝ)^(10*l) * (9/10:ℝ)^(80*l))) (by positivity : 0 ≤ (2:ℝ)^l))
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

#print axioms budget
#print axioms reversal
#print axioms fold
end HiddenRowGram
