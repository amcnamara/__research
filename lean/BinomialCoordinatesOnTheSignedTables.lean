import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Rat.Cast.Order

open Finset

namespace BinomialCoordinatesOnTheSignedTables

/-!
Integral multiples after substitution in a multivariate Newton expansion.
At the application the arguments are triangular coordinates on an affine
lattice. The tests of the binomial products are integers, with arbitrary
sign, whereas the polynomial initially has rational coefficients.
-/

variable {I : Type} [Fintype I]

def entry (a k : I → ℕ) : ℤ := ∏ i, ((a i).choose (k i) : ℤ)

theorem lower (a k : I → ℕ) (ne : k ≠ a) (h : entry a k ≠ 0) :
    ∑ i, k i < ∑ i, a i := by
  have le (i : I) : k i ≤ a i := by
    by_contra! bad
    exact h (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt bad]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,lt_of_le_of_ne (le i) hi⟩

def multiple (m : ℤ) (z : ℚ) : Prop := ∃ v : ℤ, z = m * (v : ℚ)

theorem combine {m : ℤ} (D : Finset (I → ℕ)) (f : (I → ℕ) → ℚ)
    (h : ∀ k ∈ D, multiple m (f k)) : multiple m (∑ k ∈ D, f k) := by
  classical
  have aux (k : I → ℕ) : ∃ v : ℤ, k ∈ D → f k = m * (v : ℚ) := by
    by_cases hk : k ∈ D
    · obtain ⟨v,hv⟩ := h k hk
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun hx => (hk hx).elim⟩
  choose g hg using aux
  refine ⟨∑ k ∈ D, g k, ?_⟩
  rw [Int.cast_sum, mul_sum]
  exact sum_congr rfl hg

theorem coefficients (D : Finset (I → ℕ)) (c : (I → ℕ) → ℚ) (m : ℤ)
    (eval : ∀ a ∈ D, multiple m (∑ k ∈ D, c k * (entry a k : ℚ))) :
    ∀ a ∈ D, multiple m (c a) := by
  classical
  suffices ∀ n : ℕ, ∀ a ∈ D, (∑ i, a i) = n → multiple m (c a) from
    fun a ha => this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha hn
    have rem : multiple m (∑ k ∈ D.erase a, c k * (entry a k : ℚ)) := by
      apply combine
      intro k hk
      by_cases e : entry a k = 0
      · exact ⟨0,by simp [e]⟩
      rw [mem_erase] at hk
      have lt := lower a k hk.1 e
      rw [hn] at lt
      obtain ⟨v,hv⟩ := ih _ lt k hk.2 rfl
      exact ⟨v * entry a k,by simp [hv,mul_assoc]⟩
    obtain ⟨u,hu⟩ := rem
    obtain ⟨v,hv⟩ := eval a ha
    rw [← sum_erase_add _ _ ha, hu, show entry a a = 1 by simp [entry]] at hv
    simp only [Int.cast_one, mul_one] at hv
    exact ⟨v-u,by rw [Int.cast_sub, mul_sub,← hv, add_comm, add_sub_cancel_right]⟩

theorem transfer (D : Finset (I → ℕ)) (c : (I → ℕ) → ℚ) (m : ℤ)
    (eval : ∀ a ∈ D, multiple m (∑ k ∈ D, c k * (entry a k : ℚ)))
    (l : (I → ℕ) → ℤ) :
    multiple m (∑ k ∈ D, c k * (l k : ℚ)) := by
  apply combine
  intro k hk
  obtain ⟨v,hv⟩ := coefficients D c m eval k hk
  exact ⟨v*l k,by simp [hv,mul_assoc]⟩

#print axioms lower
#print axioms combine
#print axioms coefficients
#print axioms transfer
end BinomialCoordinatesOnTheSignedTables
