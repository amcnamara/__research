import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous public labels. A is the set of nonzero output frequencies.
W a is the admissible set of matrix frequencies at output frequency a.
No positivity or normalization of the list amplitude f is needed here. -/
namespace ForcedPublicMaskBatch
open Finset

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- On a forced mask every frequency in the coset gives the desired
character. Else pair the frequencies by translating one row by a
difference which that mask detects. -/
theorem forced_sum (S : Finset J) (g : J → ℝ) (c : ℝ) (yes : Prop)
    [Decidable yes] (aligned : yes → ∀ j ∈ S, g j = c)
    (cancel : ¬ yes → ∃ e : ↥S ≃ ↥S, ∀ j : ↥S, g (e j) = -g j) :
    ∑ j ∈ S, g j = (if yes then (S.card : ℝ) else 0) * c := by
  split
  next h => simp [sum_congr rfl (aligned h)]
  next h =>
    obtain ⟨e, flip⟩ := cancel h
    have eq := e.sum_comp (fun j => g j.val)
    simp only [flip, sum_neg_distrib] at eq
    have z : ∑ j : ↥S, g j.val = 0 := by linarith
    rw [← S.sum_attach g, zero_mul]
    exact z

/-- The term subtracted on the left uses the actual size (or signed
weight) on each input. An average cap does not replace it in this identity. -/
theorem excess (f : X → Y → ℝ) (y : X → Y) (p : X → ℝ)
    (A : Finset I) (W : I → Finset J) (χ : I → Y → ℝ) (K : J → X → ℝ)
    (q : ℝ) (h : ∀ a ∈ A, ∀ x, ∑ w ∈ W a, K w x = p x * χ a (y x))
    (orth : ∀ b c, ∑ a ∈ A, χ a b * χ a c = (if b = c then q else 0) - 1) :
    (∑ x, p x * (q * f x (y x) - ∑ c, f x c)) =
      ∑ a ∈ A, ∑ w ∈ W a, ∑ x, ∑ c, f x c * χ a c * K w x := by
  have inner (a : I) (ha : a ∈ A) :
      (∑ w ∈ W a, ∑ x, ∑ c, f x c * χ a c * K w x) =
       ∑ x, ∑ c, p x * f x c * (χ a (y x) * χ a c) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum, h a ha]
    ring
  rw [sum_congr rfl inner, sum_comm (s := A)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := A)]
  simp_rw [← mul_sum, orth, mul_sub, mul_one, mul_ite, mul_zero]
  simp [sum_sub_distrib, mul_sum]
  ring

theorem joint_energy (f : X → Y → ℝ) (y : X → Y) (p : X → ℝ)
    (A : Finset I) (W : I → Finset J) (χ : I → Y → ℝ) (K : J → X → ℝ)
    (q : ℝ) (h : ∀ a ∈ A, ∀ x, ∑ w ∈ W a, K w x = p x * χ a (y x))
    (orth : ∀ b c, ∑ a ∈ A, χ a b * χ a c = (if b = c then q else 0) - 1) :
    (∑ x, p x * (q * f x (y x) - ∑ c, f x c)) ^ 2 ≤
      (∑ a ∈ A, ((W a).card : ℝ)) *
      ∑ a ∈ A, ∑ w ∈ W a, (∑ x, ∑ c, f x c * χ a c * K w x)^2 := by
  rw [excess f y p A W χ K q h orth]
  have cs := sum_mul_sq_le_sq_mul_sq (A.sigma (fun a => W a))
    (fun _ => (1 : ℝ)) (fun z => ∑ x, ∑ c, f x c * χ z.1 c * K z.2 x)
  rw [sum_sigma, sum_sigma, sum_sigma] at cs
  simpa using cs

#print axioms forced_sum
#print axioms excess
#print axioms joint_energy
end ForcedPublicMaskBatch
