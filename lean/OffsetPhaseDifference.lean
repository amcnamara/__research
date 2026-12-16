import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The data are not supplied to the difference measurement. A and B can
    be complex Hilbert spaces with their real inner products. All returned
    vectors are unnormalized. -/
namespace OffsetPhaseDifference
open Finset
open scoped RealInnerProductSpace

variable {I G A B : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Lower bound from a single adjoint, difference character and forward map.
    I indexes the valid outcomes retained in the argument, not by the decoder.
    The detector probability has an additional uniform-offset denominator. -/
theorem recover (ψ : A) (hψ : ‖ψ‖ = 1)
    (T : A → B) (S : B → A)
    (dual : ∀ y x, ⟪S y, x⟫ = ⟪y, T x⟫) (small : ∀ y, ‖S y‖ ≤ ‖y‖)
    (D : I → A → A) (self : ∀ i x y, ⟪D i x, y⟫ = ⟪x, D i y⟫)
    (unit : ∀ i x, ‖D i x‖ = ‖x‖)
    (delta : I → I → G) (phase : G → A → A)
    (law : ∀ i j x, D j (D i x) = phase (delta i j) x)
    (v : I → B) (correct : ∀ i, T (D i ψ) = v i)
    (P : ℝ) (score : (∑ i, ‖v i‖^2) = P) (large : 1 ≤ P) :
    (P^2-P)^2 ≤ (Fintype.card I : ℝ) * P *
      (∑ i, ∑ j, if i = j then 0 else ‖T (phase (delta i j) (S (v i)))‖^2) := by
  let h (i : I) := D i (S (v i))
  have source : ⟪∑ i, h i, ψ⟫ = P := by
    rw [sum_inner, ← score]
    refine sum_congr rfl fun i _ => ?_
    dsimp [h]
    rw [self, dual, correct, real_inner_self_eq_norm_sq]
  have lower : P^2 ≤ ∑ i, ∑ j, ⟪h j, h i⟫ := by
    have h1 := real_inner_le_norm (∑ i, h i) ψ
    rw [source, hψ, mul_one] at h1
    calc
      _ ≤ ‖∑ i, h i‖^2 := by nlinarith
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq, inner_sum]
        exact sum_congr rfl fun i _ => sum_inner _ _ _
  let A1 (x : I × I) := ‖v x.2‖
  let A2 (x : I × I) :=
    if x.1 = x.2 then (0:ℝ) else ‖T (phase (delta x.1 x.2) (S (v x.1)))‖
  have off : P^2 - P ≤ ∑ x : I × I, A1 x * A2 x := by
    rw [Fintype.sum_prod_type, sub_le_iff_le_add, ← score, ← sum_add_distrib]
    rw [score]
    refine lower.trans (sum_le_sum fun i _ => ?_)
    have diag : (∑ j : I, if i=j then ‖v i‖^2 else 0) = ‖v i‖^2 := by simp
    rw [← diag, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    dsimp [A1,A2]
    by_cases e : i = j
    · subst j
      simp only [if_true, mul_zero, zero_add, real_inner_self_eq_norm_sq]
      dsimp [h]
      rw [unit]
      exact pow_le_pow_left₀ (norm_nonneg _) (small _) 2
    · simp only [if_neg e, add_zero]
      dsimp [h]
      rw [self, law, dual]
      exact real_inner_le_norm _ _
  have cs := sum_mul_sq_le_sq_mul_sq univ A1 A2
  have first : ∑ x, A1 x ^ 2 = (Fintype.card I : ℝ) * P := by
    rw [Fintype.sum_prod_type]
    simp [A1, score]
  have second : (∑ x, A2 x^2) =
      ∑ i, ∑ j, if i=j then 0 else ‖T (phase (delta i j) (S (v i)))‖^2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [A2]
    split <;> simp
  rw [first,second] at cs
  exact (pow_le_pow_left₀ (by nlinarith) off 2).trans cs

#print axioms recover
end OffsetPhaseDifference
