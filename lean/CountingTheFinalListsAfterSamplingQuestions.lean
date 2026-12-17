import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SampledQuestions

open Finset

variable {X I : Type*} [Fintype X]

/-- A single action list cannot mark an entire large set of inputs
    if the maximum absolute deviation on the set is small on average.
    The maximizing action need not agree across different samples. -/
theorem few {A : Type*} (t : Finset I) (K : ℕ)
    (g : I → A → X → ℝ) (chosen : I → A) (v : ℝ)
    (large : ∀ B : Finset X, K ≤ B.card →
      ∑ i ∈ t, |∑ x ∈ B, g i (chosen i) x| ≤ (B.card : ℝ) * v) :
    #{x | v < ∑ i ∈ t, g i (chosen i) x} ≤ K := by
  classical
  let B : Finset X := {x | v < ∑ i ∈ t, g i (chosen i) x}
  change B.card ≤ K
  by_contra! h
  have hlt : ∑ _x ∈ B, v < ∑ x ∈ B, ∑ i ∈ t, g i (chosen i) x :=
    sum_lt_sum_of_nonempty (card_pos.mp ((Nat.zero_le K).trans_lt h))
      fun x hx => (mem_filter.mp hx).2
  rw [sum_const, nsmul_eq_mul, sum_comm] at hlt
  exact (not_lt_of_ge ((sum_le_sum fun _ _ => le_abs_self _).trans (large B h.le))) hlt

/-- Count small-probability histories with the feedback budget, then
    count the other conditional bounds with the early reply budget. -/
theorem prices (t : Finset I) (mass prob gain e : I → ℝ)
    (N err A S J u : ℝ)
    (hm : ∀ i ∈ t, 0 ≤ mass i) (hp : ∀ i ∈ t, 0 ≤ prob i)
    (hist : ∑ i ∈ t, prob i ≤ A)
    (total : ∑ i ∈ t, prob i * mass i = N)
    (rare : ∑ i ∈ t, e i ≤ err)
    (c : 0 ≤ S + J*u)
    (est : ∀ i ∈ t, (gain i - e i)^2 ≤
        (prob i * mass i) * (prob i * (S + J*u))) :
    (∑ i ∈ t, gain i - ∑ i ∈ t, e i)^2 ≤ N * A * (S + J*u) ∧
      ∑ i ∈ t, e i ≤ err := by
  have p : ∀ i ∈ t, 0 ≤ prob i * mass i := fun i hi =>
    mul_nonneg (hp i hi) (hm i hi)
  have hpN : 0 ≤ N := total ▸ sum_nonneg p
  have q := sum_mul_sq_le_sq_mul_sq t (fun i => Real.sqrt (prob i * mass i))
    (fun i => Real.sqrt (prob i * (S + J*u)))
  refine ⟨?_, rare⟩
  rw [← sum_sub_distrib, ← sq_abs]
  have small : ∀ i ∈ t, |gain i - e i| ≤ Real.sqrt (prob i * mass i) *
      Real.sqrt (prob i * (S + J*u)) := by
    intro i hi
    rw [← Real.sqrt_mul (p i hi)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact est i hi
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum small)) 2).trans (q.trans ?_)
  rw [sum_congr rfl (fun i hi => Real.sq_sqrt (p i hi)),
        sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hp i hi) c)),
        total, ← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hist hpN) c

#print axioms few
#print axioms prices

end SampledQuestions
