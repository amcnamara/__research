import Mathlib

/-! The projection of the odd support onto one leading monomial.
Counting fibers over the binary field uses the constant and affine cases
of 'truncation'. The other two lemmas count actual points over ℕ. -/
namespace PeelingTheOddAddressFibers
open Finset

variable {Ω I : Type} [Fintype Ω] [DecidableEq I]

/-- Substitute s_i + c_i in a moment, in particular c_i = 1+t_i.
For d = 0 only the constant term remains. For d = 1 this is affine. -/
theorem truncation (S : Finset I) (x : Ω → I → ZMod 2)
    (w : Ω → ZMod 2) (c : I → ZMod 2) (d : ℕ)
    (small : ∀ J ∈ S.powerset, d < (S \ J).card →
        (∑ a, w a * ∏ i ∈ J, x a i) = 0) :
    (∑ a, w a * ∏ i ∈ S, (x a i + c i)) =
    ∑ J ∈ S.powerset.filter (fun J => (S \ J).card ≤ d),
        (∑ a, w a * ∏ i ∈ J, x a i) * ∏ i ∈ S \ J, c i := by
  simp_rw [prod_add, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun J hJ => ?_
  rw [← sum_mul]
  split
  · rfl
  · rw [small J hJ (by omega), zero_mul]

/-- Flipping the affine guess on a singleton erases it. Every other
odd fiber costs at most one extra point. -/
theorem descent {A : Type} [Fintype A] (size next : A → ℕ)
    (odd : ∀ a, Odd (size a)) (single : ∀ a, size a = 1 → next a = 0)
    (growth : ∀ a, next a ≤ size a + 1) :
    (∑ a, next a) + 2 * Fintype.card A ≤ 2 * ∑ a, size a := by
  have h (a : A) : next a + 2 ≤ 2 * size a := by
    obtain ⟨k,hk⟩ := odd a
    have := growth a
    have := single a
    omega
  have t := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm _ 2, ← mul_sum] at t
  exact t

/-- Extend the sequence by zeros when the support vanishes. -/
theorem rounds (r : ℕ) (m : ℕ → ℕ) (start : m 0 < 2^(r+1))
    (step : ∀ i, m i = 0 ∧ m (i+1) = 0 ∨ m (i+1) + 2^(r+1) ≤ 2 * m i) :
    m (r+1) = 0 := by
  have inductionBound (k : ℕ) : m k = 0 ∨ m k + 2^k ≤ 2^(r+1) := by
    induction k with
    | zero => simp only [pow_zero]; omega
    | succ k ih =>
        have s := step k
        rw [pow_succ _ k]
        omega
  have := inductionBound (r+1)
  omega

#print axioms truncation
#print axioms descent
#print axioms rounds
end PeelingTheOddAddressFibers
