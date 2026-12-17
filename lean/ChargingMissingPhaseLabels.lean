import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MissingPhase

open Finset

variable {A : Type*} [Fintype A]

/-- No lift of an odd face has a vanishing signed integer sum. -/
theorem odd (b c : A → ℤ) (s : ∀ i, c i = 1 ∨ c i = -1)
    (e : (∑ i, b i) % 2 = 1) : (∑ i, c i * b i) ≠ 0 := by
  have h : (∑ i, c i * b i) =
      (∑ i, b i) - 2 * ∑ i, if c i = 1 then 0 else b i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases s i with h | h <;> simp [h]
    ring
  omega

def coeff (c : A → A → ℤ) (x : A → ℝ) (j : A) :=
  ∑ i, (c j i : ℝ) * x i

variable [DecidableEq A]

theorem energy (c : A → A → ℤ)
    (ortho : ∀ i j, (∑ a, (c a i : ℝ) * c a j) =
       if i = j then (Fintype.card A : ℝ) else 0) (x : A → ℝ) :
    ∑ j, (coeff c x j)^2 = Fintype.card A * ∑ i, (x i)^2 := by
  have e : ∀ a, (coeff c x a)^2 =
      ∑ i, ∑ j, (c a i : ℝ) * c a j * (x i * x j) := by
    intro a
    rw [sq, coeff, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, ortho]
  simp [ite_mul, sq]

/-- Phase errors are in units of π. This holds for all lifts,
    allowing a different multiple of two at every point. -/
theorem missing (c : A → A → ℤ)
    (signs : ∀ a i, c a i = 1 ∨ c a i = -1)
    (ortho : ∀ i j, (∑ a, (c a i : ℝ) * c a j) =
       if i = j then (Fintype.card A : ℝ) else 0)
    (b : A → ℤ) (e : (∑ i, b i) % 2 = 1) (x : A → ℝ)
    (s : Finset A) (h : ∀ a ∈ s, coeff c x a = 0) :
    (s.card : ℝ) ≤ Fintype.card A * ∑ i, (x i - b i)^2 := by
  let y := fun i => x i - b i
  rw [← energy c ortho y]
  calc
    _ = ∑ _a ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ s, (coeff c y a)^2 := by
      refine sum_le_sum fun a ha => ?_
      let v := ∑ i, c a i * b i
      have hv : v ≠ 0 := odd b (c a) (signs a) e
      have hv' : v ≤ -1 ∨ 1 ≤ v := by omega
      have hy : coeff c y a = -(v : ℝ) := by
        have eh := h a ha
        unfold coeff at *
        simp only [y, v, mul_sub, sum_sub_distrib, eh, zero_sub]
        push_cast
        rfl
      rw [hy, neg_sq]
      rcases hv' with hl | hr
      · have hl' : (v : ℝ) ≤ -1 := by exact_mod_cast hl
        nlinarith [sq_nonneg ((v : ℝ) + 1)]
      · have hr' : (1 : ℝ) ≤ v := by exact_mod_cast hr
        nlinarith [sq_nonneg ((v : ℝ) - 1)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

#print axioms MissingPhase.missing

end MissingPhase
