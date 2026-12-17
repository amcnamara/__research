import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
Two local polynomial tests used on the same unsigned grouping.
The first counts ordered *distinct* matching labels, including
coincidences of two different candidates at the same observation.
The second checks the scalar-square identity before applying the
signed functional. A local projector need not commute with all signs.
-/
namespace AddressLabels
open Finset

variable {ι A : Type*} [Ring A]

theorem ordered [DecidableEq ι] (s : Finset ι) (e : ι → A)
    (he : ∀ i ∈ s, e i * e i = e i) :
    (∑ i ∈ s, e i) * ((∑ i ∈ s, e i) - 1) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, e i * e j := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sub, mul_one, mul_sum, ← add_sum_erase s _ hi, he i hi, add_sub_cancel_left]

theorem decrement (m g : A) :
    m - m * g = m * (1 - m * g) + m * (m - 1) * g := by
  noncomm_ring

variable [Algebra ℝ A]

/-- A signed group entry either commutes with P or takes it to an
orthogonal space. Average over the group of Q. -/
theorem compression (P Q : A) (s : Finset ι) (g : ι → A)
    (t : ℝ) (a : ι → ℝ)
    (hp : P * P = P) (hq : Q = ∑ i ∈ s, t • g i)
    (h : ∀ i ∈ s, g i * Q = Q)
    (dichotomy : ∀ i ∈ s,
       (P * g i * P = P * g i ∧ a i = t) ∨ (P * g i * P = 0 ∧ a i = 0)) :
    (P * Q * P) * (P * Q * P) = (∑ i ∈ s, a i) • (P * Q * P) := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (P * Q) P P, hp]
  conv_lhs => lhs; lhs; lhs; rhs; rw [hq]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, sum_smul]
  apply sum_congr rfl
  intro i hi
  rcases dichotomy i hi with hc | hc
  · rw [hc.1, hc.2, mul_assoc P, h i hi]
  · rw [hc.1, hc.2, zero_mul, zero_mul, smul_zero, zero_smul]

/-- After dividing both sides by s>0, the right side is a square
plus a nonnegative multiple of T whenever 0≤a≤s and T is positive. -/
theorem square (T : A) (s a : ℝ) (h : T * T = a • T) :
    s • (s • (1:A) - T) =
    (s • (1:A) - T) * (s • (1:A) - T) + (s - a) • T := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    h, sub_smul, smul_sub]
  abel

end AddressLabels

#print axioms AddressLabels.ordered
#print axioms AddressLabels.decrement
#print axioms AddressLabels.compression

#print axioms AddressLabels.square
