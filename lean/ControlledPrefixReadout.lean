import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ControlledPrefixReadout
open Complex
open scoped BigOperators ComplexConjugate

noncomputable def pairScore (a b : ℂ) : ℝ :=
  (2 * (a * conj b).re) / (normSq a + normSq b)

theorem score_le (a b : ℂ) : |pairScore a b| ≤ 1 := by
  unfold pairScore
  by_cases h : normSq a + normSq b = 0
  · simp [h]
  have hp : 0 < normSq a + normSq b :=
    lt_of_le_of_ne (add_nonneg (normSq_nonneg a) (normSq_nonneg b)) (Ne.symm h)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  rw [abs_le]
  simp only [Complex.mul_re, conj_re, conj_im, normSq_apply]
  constructor
  · nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]
  · nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

private theorem twice (a b : ℂ) :
    normSq a * pairScore a b + normSq b * pairScore b a =
    2 * (a * conj b).re := by
  by_cases ha : a = 0
  · subst a
    simp [pairScore]
  have hp : 0 < normSq a + normSq b :=
    add_pos_of_pos_of_nonneg (normSq_pos.mpr ha) (normSq_nonneg _)
  have h : (b * conj a).re = (a * conj b).re := by
    simp only [Complex.mul_re, conj_re, conj_im]
    ring
  unfold pairScore
  rw [h, add_comm (normSq b), ← add_mul]
  field_simp

/-- Swapping the two prefixes keeps the suffix unchanged. No regularity,
    nonvanishing or independence is required of the amplitude array. -/
theorem prefix_swap {X : Type} [Fintype X] (z : X → X → ℂ) :
    (∑ i, ∑ j, normSq (z i j) * pairScore (z i j) (z j i)) =
    ∑ i, ∑ j, (z i j * conj (z j i)).re := by
  let f (i j : X) := normSq (z i j) * pairScore (z i j) (z j i)
  have eq : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset X) = _) fun i _ =>
    Finset.sum_congr (rfl : (Finset.univ : Finset X) = _) fun j _ => twice (z i j) (z j i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold f at eq
  rw [eq] at h
  linarith

#print axioms score_le
#print axioms prefix_swap
end ControlledPrefixReadout
