import Mathlib

namespace ChargingThePrivateGuardAfterAnAffineChange
open Finset Real
variable {X : Type} [Fintype X]

/-- The squared Fourier distribution w of the square roots of the class
masses has density at most K against p.  S is the sum of n linearly
independent coin signs.  Charge its mean in that distribution. -/
theorem rankCharge (p w S : X → ℝ) (K θ : ℝ) (n : ℕ)
    (hk : 0 ≤ K) (ht : 0 ≤ θ) (hw : ∀ x, 0 ≤ w x)
    (htotal : ∑ x, w x = 1) (hd : ∀ x, w x ≤ K * p x)
    (hm : n * θ ≤ ∑ x, w x * S x)
    (mgf : ∑ x, p x * exp (θ * S x) = (cosh θ)^n) :
    exp (n * θ^2 / 2) ≤ K := by
  let a : ℝ := n * θ^2
  have lower : 1 ≤ ∑ x, w x * ((θ * S x - a) + 1) := by
    simp_rw [mul_add, mul_sub, ← mul_assoc, mul_one]
    have t : ∑ x, w x * θ * S x = θ * (∑ x, w x * S x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [sum_add_distrib, sum_sub_distrib, t, ← sum_mul, htotal]
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hm ht]
  have hh : exp a ≤ K * exp (a/2) := by
    calc
      exp a = 1 * exp a := by ring
      _ ≤ (∑ x, w x * ((θ * S x - a) + 1)) * exp a :=
        mul_le_mul_of_nonneg_right lower (exp_pos _).le
      _ ≤ ∑ x, K * (p x * exp (θ * S x)) := by
        rw [sum_mul]
        refine sum_le_sum fun x _ => ?_
        rw [mul_assoc, ← mul_assoc K]
        calc
          _ ≤ w x * (exp (θ * S x - a) * exp a) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le) (hw _)
          _ = w x * exp (θ * S x) := by rw [← exp_add, sub_add_cancel]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hd _) (exp_pos _).le
      _ = K * (cosh θ)^n := by rw [← mul_sum, mgf]
      _ ≤ K * exp (θ^2 / 2)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cosh_pos θ).le (cosh_le_exp_half_sq θ) n) hk
      _ = _ := by rw [← exp_nat_mul, show (n : ℝ) * (θ^2/2) = a/2 by dsimp [a]; ring]
  apply le_of_mul_le_mul_right _ (exp_pos (a/2))
  rw [← exp_add, show (n : ℝ) * θ^2 / 2 + a/2 = a by dsimp [a]; ring]
  exact hh

/-- While uncovered high biases still have weight at least θ, the
expected charge 2^(-rank) drops by a factor of at least 1-θ/2. -/
theorem sampleCharge (p h cost : X → ℝ) (θ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (htotal : ∑ x, p x = 1)
    (hh : θ ≤ ∑ x, p x * h x)
    (hcost : ∀ x, cost x ≤ 1 - h x / 2) :
    ∑ x, p x * cost x ≤ 1 - θ / 2 := by
  calc
    _ ≤ ∑ x, (p x - p x * h x / 2) := by
        refine sum_le_sum fun x _ => ?_
        linarith only [mul_le_mul_of_nonneg_left (hcost x) (hp x)]
    _ ≤ _ := by rw [sum_sub_distrib, ← sum_div, htotal]; linarith

/-- After uniform extension, only labels outside the chosen span
can contribute an error. Their absolute bias is bounded by θ plus
an exception indicator with weighted mean at most θ. -/
theorem roundingError (p e h : X → ℝ) (θ : ℝ) (hp : ∀ x, 0 ≤ p x)
    (htotal : ∑ x, p x = 1)
    (herr : ∀ x, |e x| ≤ θ + h x)
    (hm : ∑ x, p x * h x ≤ θ) :
    |∑ x, p x * e x| ≤ 2 * θ := by
  calc
    _ ≤ ∑ x, |p x * e x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (p x * θ + p x * h x) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hp x), ← mul_add]
      exact mul_le_mul_of_nonneg_left (herr x) (hp x)
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul, htotal]; linarith

/-- The sixteenth power of the union bound base when each sign
triple fails with probability 1/8 and the loss floor is R/16. -/
theorem guardGap : (2 * ((57 : ℚ) / 64)^8)^16 * 8 < 1 := by norm_num

#print axioms rankCharge
#print axioms sampleCharge
#print axioms roundingError
#print axioms guardGap
end ChargingThePrivateGuardAfterAnAffineChange
