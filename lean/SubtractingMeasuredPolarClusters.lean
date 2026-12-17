import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
The terminal complement may be indefinite. It is compared with a square
and one positive term per cluster. Different clusters need not commute.
-/
namespace MeasuredPolarClusters
open Finset

variable {ι A : Type*} [Ring A]

theorem residual [DecidableEq ι] (s : Finset ι) (d : ι → A) :
    1 - ∑ i ∈ s, d i =
    (1 - ∑ i ∈ s, d i) * (1 - ∑ i ∈ s, d i) +
      ∑ i ∈ s, (d i - d i * d i) -
      ∑ i ∈ s, ∑ j ∈ s.erase i, d i * d j := by
  have cross : (∑ i ∈ s, d i) * (∑ i ∈ s, d i) =
      ∑ i ∈ s, d i * d i + ∑ i ∈ s, ∑ j ∈ s.erase i, d i * d j := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum, add_sum_erase s (fun j ↦ d i * d j) hi]
  rw [sub_mul, one_mul, mul_sub, mul_one, cross, sum_sub_distrib]
  abel

/-- Fixed character projection P sees the scalar multiplicity m.
The statement applies with a central scalar times the identity as m. -/
theorem eigen_power (P M m : A) (h : P * M = P * m) (hc : Commute M m)
    (n : ℕ) : P * M ^ n = P * m ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← (hc.pow_right n).eq,
        ← mul_assoc, h, mul_assoc, ← pow_succ']

theorem double_jump (u v c a : ℝ) :
    (u-v)^2*a =
    (u-c)^2*a - 2*(u-c)*a*(v-c) + a*(v-c)^2 := by ring

theorem absorb (a b c d : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (ha : 0 ≤ a) (h : a ≤ b+c*a) (g : d ≥ -(c*a)) : d ≥ -2*c*b := by
  have : a ≤ 2*b := by nlinarith
  nlinarith

end MeasuredPolarClusters
#print axioms MeasuredPolarClusters.residual
#print axioms MeasuredPolarClusters.eigen_power
#print axioms MeasuredPolarClusters.double_jump
#print axioms MeasuredPolarClusters.absorb
