import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace TranslatedGapRows
open Finset

/-- Prefix rows need not agree on their gap direction or number of cosets.
M is the number of labels represented, K the number of used cosets and
D the available ordered differences. w is a common nonnegative weight. -/
theorem average {α : Type} [Fintype α] (w K M D : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, 0 ≤ K i)
    (hm : ∀ i, 0 ≤ M i) (hd : ∀ i, 0 ≤ D i)
    (pair : ∀ i, (M i)^2 ≤ K i * (M i + D i)) :
    (∑ i, w i * M i)^2 ≤
      (∑ i, w i * K i) * ((∑ i, w i * M i) + ∑ i, w i * D i) := by
  have p (i : α) : w i * M i ≤
      Real.sqrt (w i * K i) * Real.sqrt (w i * M i + w i * D i) := by
    rw [← Real.sqrt_mul (mul_nonneg (hw i) (hk i))]
    apply Real.le_sqrt_of_sq_le
    rw [← mul_add, mul_mul_mul_comm, mul_pow, ← sq]
    exact mul_le_mul_of_nonneg_left (pair i) (sq_nonneg _)
  have h := Real.sum_sqrt_mul_sqrt_le univ (f := fun i => w i * K i)
      (g := fun i => w i * M i + w i * D i)
      (fun i => mul_nonneg (hw i) (hk i))
      (fun i => add_nonneg (mul_nonneg (hw i) (hm i)) (mul_nonneg (hw i) (hd i)))
  have s := (sum_le_sum (s := univ) (fun i _ => p i)).trans h
  rw [← Real.sqrt_mul (sum_nonneg (fun i _ => mul_nonneg (hw i) (hk i))),
    sum_add_distrib] at s
  exact (Real.le_sqrt (sum_nonneg (fun i _ => mul_nonneg (hw i) (hm i)))
    (mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (hk i))
       (add_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (hm i))
         (sum_nonneg fun i _ => mul_nonneg (hw i) (hd i))))).mp s

/-- Use the lower charge per label after the weighted quadratic bound. -/
theorem price (a b s l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cover : l ≤ s) (total : s^2 ≤ a * (s + b)) :
    l ≤ a + Real.sqrt (a * b) := by
  apply cover.trans
  by_contra! h
  have hs : 0 < s - a := by linarith [Real.sqrt_nonneg (a*b)]
  nlinarith [Real.sq_sqrt (mul_nonneg ha hb), mul_nonneg ha hs.le,
    mul_pos (show 0 < s - a - Real.sqrt (a*b) by linarith)
      (add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg (a*b)))]

#print axioms average
#print axioms price
end TranslatedGapRows
