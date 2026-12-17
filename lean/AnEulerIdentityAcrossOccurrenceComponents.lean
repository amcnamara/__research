import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! For a monomial with nonzero determinant, beta is the excess
number of pairs at a label. Gamma is the transfer from the name
block to the clause block. A and B mark selected components at
the two ends. The current label j joins different components. -/

namespace OccurrenceComponents
variable {R I : Type*} [CommRing R]

theorem weight (S : Finset I) (j : I) (hj : j ∈ S)
    (a b beta gamma : I → R)
    (clauses : ∑ i ∈ S, a i * (beta i + gamma i) = 0)
    (names : ∑ i ∈ S, b i * (beta i - gamma i) = 0)
    (side : a j - b j = 1)
    (within : ∀ i ∈ S, i ≠ j → a i = b i ∨ gamma i = 0) :
    (∑ i ∈ S, (a i + b i) * beta i) + gamma j = 0 := by
  have one : (∑ i ∈ S, (a i - b i) * gamma i) = gamma j := by
    rw [Finset.sum_eq_single_of_mem j hj, side, one_mul]
    intro i hi h
    rcases within i hi h with he|he
    · rw [he, sub_self, zero_mul]
    · rw [he, mul_zero]
  calc
    _ = (∑ i ∈ S, a i * (beta i + gamma i)) +
        ∑ i ∈ S, b i * (beta i - gamma i) := by
      rw [← one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [clauses, names, add_zero]

#print axioms weight
end OccurrenceComponents
