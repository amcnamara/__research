import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace WeightOnTheCommonPool
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C]
variable (χ : C → V → ℤ)

/-- For binary signs, changing one character bit at a differing coordinate
    supplies the required permutation. -/
theorem orthogonal (square : ∀ c x, χ c x * χ c x = 1)
    (flip : ∀ x y, x ≠ y → ∃ e : C ≃ C, ∀ c,
       χ (e c) x * χ (e c) y = -(χ c x * χ c y)) (x y : V) :
    ∑ c, χ c x * χ c y = if x = y then (Fintype.card C : ℤ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [square]
  · rw [if_neg h]
    obtain ⟨e,he⟩ := flip x y h
    have eq := e.sum_comp (fun c => χ c x * χ c y)
    simp only [he, sum_neg_distrib] at eq
    linarith

/-- The unnormalized inverse transform retains repeated endpoint labels. -/
theorem coefficient [AddCommMonoid V] {I : Type*} [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (zero : ∀ c, χ c 0 = 1)
    (pair : ∀ c u v, χ c (u + v) = χ c u * χ c v)
    (orth : ∀ x y, ∑ c, χ c x * χ c y =
      if x = y then (Fintype.card C : ℤ) else 0)
    (a : ∀ i, J i → V) (w : ∀ i, J i → ℤ) (target : V) :
    (∑ c, χ c target * ∏ i, ∑ j, χ c (a i j) * w i j) =
      (Fintype.card C : ℤ) * ∑ x : ∀ i, J i,
        if target = ∑ i, a i (x i) then ∏ i, w i (x i) else 0 := by
  have chars (c : C) (x : ∀ i, J i) (s : Finset I) :
      ∏ i ∈ s, χ c (a i (x i)) = χ c (∑ i ∈ s, a i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [zero]
    | @insert b s hb ih => rw [prod_insert hb, sum_insert hb, ih, pair]
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [prod_mul_distrib, chars _ x univ, ← mul_assoc]
  rw [← sum_mul, orth]
  split <;> simp

#print axioms orthogonal
#print axioms coefficient
end WeightOnTheCommonPool
