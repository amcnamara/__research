import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourSiteForcedSigns
open Finset

/-- A passive port has agreeing values. Four NAE constraints with
the new site as hub, then a fifth giving the first port priority. -/
theorem connector (a b c d y : Bool) :
    ((a = y ∨ c = y) ∧ (a = y ∨ d = y) ∧
      (b = y ∨ c = y) ∧ (b = y ∨ d = y) ∧ (a = b → a = y)) ↔
    ((a = b ∨ c = d) ∧ y = if a = b then a else c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases y <;> decide

/-- The number of independent sets away from a unique maximum is
bounded by 2^M. Their total contribution times 2^(2M) is at most the
maximum's contribution. No bound on the degrees is used. -/
theorem exceptions {I : Type*} (s : Finset I) (M base K : ℕ) (size : I → ℕ)
    (count : s.card ≤ 2^M) (loss : ∀ i ∈ s, size i + 1 ≤ K) :
    (∑ i ∈ s, (2:ℕ)^(base + 3*M*size i)) * 2^(2*M) ≤ 2^(base + 3*M*K) := by
  have hh : ∀ i ∈ s,
      2^(base + 3*M*size i) * (2:ℕ)^(2*M) * 2^M ≤ 2^(base + 3*M*K) := by
    intro i hi
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.mul_le_mul_left (3*M) (loss i hi)
    rw [Nat.mul_add, Nat.mul_one] at h
    linarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^M from pow_pos (by decide) _)
  rw [sum_mul, sum_mul]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const, smul_eq_mul, Nat.mul_comm _ (2^M)]
  exact Nat.mul_le_mul_right _ count

/-- The active width has proposal probability w. For one seed use
r = forcing / w and q = w times the clean probability of an old
verified word. The unnormalized signed score a need not be positive. -/
theorem perSeed (a q r t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (charge : a^2 ≤ r*q) : 2*t*a ≤ (t^2/240)*r + 240*q := by
  have h : (2*t*a)^2 ≤ ((t^2/240)*r + 240*q)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left charge (sq_nonneg t),
      sq_nonneg ((t^2/240)*r - 240*q)]
  have h' : 0 ≤ (t^2/240)*r + 240*q := by
    have : 0 ≤ t^2*r := mul_nonneg (sq_nonneg t) hr
    linarith
  nlinarith

/-- b includes the law of the other seed bits but no density for width.
This bound has neither the original uniform-width loss nor a logarithmic
loss. T is the net signal after subtracting exceptional contributions. -/
theorem transfer {I : Type*} (s : Finset I) (b a q r : I → ℝ) (T : ℝ)
    (ht : 0 ≤ T) (hb : ∀ i ∈ s, 0 ≤ b i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hr : ∀ i ∈ s, 0 ≤ r i) (charge : ∀ i ∈ s, (a i)^2 ≤ r i*q i)
    (budget : ∑ i ∈ s, b i * r i ≤ 240)
    (net : T ≤ ∑ i ∈ s, b i * a i) :
    T^2 ≤ 240 * ∑ i ∈ s, b i * q i := by
  have le : ∑ i ∈ s, 2*T*(b i*a i) ≤
      ∑ i ∈ s, ((T^2/240)*(b i*r i) + 240*(b i*q i)) := by
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left
      (perSeed _ _ _ T (hq i hi) (hr i hi) (charge i hi)) (hb i hi)
    linarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at le
  nlinarith [mul_le_mul_of_nonneg_left budget (sq_nonneg T),
    mul_le_mul_of_nonneg_left net ht]

#print axioms FourSiteForcedSigns.connector
#print axioms FourSiteForcedSigns.exceptions
#print axioms FourSiteForcedSigns.transfer

end FourSiteForcedSigns
