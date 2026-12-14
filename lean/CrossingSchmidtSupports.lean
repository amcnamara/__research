import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrossingSchmidtSupports

/-- The first, weaker bound for the weighted pencil. -/
theorem crossingBlock (x c a b : ℝ)
    (hc : 0 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : x^2 + (a+b-2)*x + 1 - (a+b)*c = 0) :
    x ≤ c := by
  by_contra! h
  have ht : 0 ≤ (a+b-2) * (x-c) := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (1-c), mul_pos (sub_pos.mpr h) (show 0 < x+c by linarith)]

/-- Each pair of normalized support vectors contributes at most one
to the nuclear norm, by bounding the norms of its outer products. -/
theorem overlapRows {I : Type*} [Fintype I] (u v : I → ℝ)
    (hu : (∑ i, u i ^ 2) = 1) (hv : (∑ i, v i ^ 2) = 1) :
    (∑ i, u i * v i) ≤ 1 := by
  simpa [hu,hv] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v

/-- The fractional trace argument in the eigenbasis of a reduced state.
The vector t indicates the leading positions and w is the diagonal
of a positive contraction of at most their total weight. -/
theorem fractionalTrace {I : Type*} [Fintype I] (p t w : I → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (budget : (∑ i, w i) ≤ ∑ i, t i)
    (side : ∀ i, (t i = 1 ∧ c ≤ p i) ∨ (t i = 0 ∧ p i ≤ c))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i, p i * w i) ≤ ∑ i, p i * t i := by
  have step : ∀ i, p i * w i + c * t i ≤ p i * t i + c * w i := by
    intro i
    rcases side i with ⟨ht, h⟩ | ⟨ht, h⟩
    · rw [ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hw i).2)]
    · rw [ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hw i).1]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at z
  linarith [mul_le_mul_of_nonneg_left budget hc]

#print axioms crossingBlock
#print axioms overlapRows
#print axioms fractionalTrace

end CrossingSchmidtSupports
