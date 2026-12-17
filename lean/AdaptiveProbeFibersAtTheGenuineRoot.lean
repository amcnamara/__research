import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/- After revealing the exterior and the adaptive transcript, the remaining
   probes have a fixed linear part. Count signs on their affine fiber. -/
namespace AdaptiveProbeFibersAtTheGenuineRoot
open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]

theorem noOrientation (A : V →+ W) (b : W) (χ : V → ℤ)
    (t : V) (ht : A t = 0) (flip : ∀ x, χ (x+t) = -χ x) :
    (∑ x : V, if A x = b then χ x else 0) = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight t) (fun x => if A x = b then χ x else 0)
  have flipTerm (x : V) :
      (if A (x+t) = b then χ (x+t) else 0) =
        -(if A x = b then χ x else 0) := by
    simp [ht, flip, apply_ite Neg.neg]
  simp only [Equiv.coe_addRight, flipTerm, sum_neg_distrib] at h
  linarith

theorem fixedOrientation (A : V →+ W) (a : V) (χ : V → ℤ)
    (fixed : ∀ t, A t = 0 → ∀ x, χ (x+t) = χ x) :
    (∑ x : V, if A x = A a then χ x else 0) =
      (∑ x : V, if A x = A a then 1 else (0 : ℤ)) * χ a := by
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  split_ifs with h
  · have diff := fixed (x-a) (by rw [map_sub, h, sub_self]) a
    simpa [add_comm] using diff
  · simp

#print axioms noOrientation
#print axioms fixedOrientation
end AdaptiveProbeFibersAtTheGenuineRoot
