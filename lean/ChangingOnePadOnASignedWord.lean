import Mathlib

/-!
A hidden selector is zero with probability one half. Then the required
new final product uses both still-independent inputs. Prices below
concern guessing all selected gates, not just the first failed gate.
-/
namespace ChangingOnePadOnASignedWord
open Finset

def term (s t i j a b : Bool) : ℤ :=
  if xor ((xor a s) && (xor b t)) (xor (a && i) (b && j)) then -1 else 1

theorem unseen (s t i j : Bool) :
    |term s t i j false false + term s t i j false true +
     term s t i j true false + term s t i j true true| = 2 := by
  cases s <;> cases t <;> cases i <;> cases j <;> decide

/-- Correct an AND with arbitrary input increments, keeping its error
on the whole cube, including a gate with the wrong stored output. -/
def bump (x y s t : Bool) := xor (s && y) (t && (xor x s))

theorem gate (x y z s t : Bool) :
    xor (xor z (bump x y s t)) ((xor x s) && (xor y t)) =
    xor z (x && y) := by
  cases x <;> cases y <;> cases z <;> cases s <;> cases t <;> decide

variable {Ω I : Type} [Fintype Ω]

/-- The signed bounds for all subsets can use different affine
predictions and a common bound K on their Fourier costs. -/
theorem hit (S : Finset I) (score : I → Ω → ℝ)
    (ok : Ω → ℝ) (K : ℝ)
    (upper : ∀ x, ok x * 2^S.card ≤ ∏ i ∈ S, (1 + score i x))
    (moment : ∀ U ∈ S.powerset, (∑ x, ∏ i ∈ U, score i x) ≤
        K * Fintype.card Ω * (3/4:ℝ)^U.card) :
    (∑ x, ok x) ≤ K * Fintype.card Ω * (7/8:ℝ)^S.card := by
  classical
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^S.card by positivity)
  calc
    _ ≤ ∑ x, ∏ i ∈ S, (1 + score i x) := by
      rw [sum_mul]
      exact sum_le_sum fun x _ => upper x
    _ = ∑ U ∈ S.powerset, ∑ x, ∏ i ∈ U, score i x := by
      simp_rw [prod_one_add]
      rw [sum_comm]
    _ ≤ ∑ U ∈ S.powerset, K * Fintype.card Ω * (3/4:ℝ)^U.card := sum_le_sum moment
    _ = _ := by
      have e := prod_one_add (f := fun _ : I => (3/4:ℝ)) S
      simp only [prod_const] at e
      rw [← mul_sum, ← e, mul_assoc (K * _) _ _, ← mul_pow]
      norm_num

/-- Prefix indicators remove a first failure. The only possible
subtraction left is supported on the rare simultaneous success event.
The base weights are signed. The hit estimate must hold pointwise
before integration against them. -/
theorem loss {B : Type} [Fintype B] (μ : B → ℝ) (cost : Ω → ℝ)
    (miss : B → Ω → ℝ) (D e : ℝ)
    (rest : ∀ u, -D ≤ cost u)
    (rare : ∀ b, (∑ u, |miss b u|) ≤ e) :
    -(Fintype.card Ω : ℝ) * D - (∑ b, |μ b|) * e ≤
      ∑ u, (cost u - ∑ b, μ b * miss b u) := by
  rw [sum_sub_distrib]
  apply sub_le_sub
  · have h := sum_le_sum (s := univ) (fun u _ => rest u)
    simpa [sum_const, nsmul_eq_mul] using h
  · rw [sum_comm, sum_mul]
    refine sum_le_sum fun b _ => ?_
    calc
      _ ≤ ∑ u, |μ b| * |miss b u| := sum_le_sum fun u _ => by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (rare b) (abs_nonneg _)

#print axioms unseen
#print axioms gate
#print axioms hit
#print axioms loss
end ChangingOnePadOnASignedWord
