import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace SingleHistoryPrice

/-- Price every proposal with the indicated support, including proposals
    with failure mass. No positivity assumption on the contributions. -/
theorem single_atom_price {I : Type} [Fintype I] (q t : I → ℝ)
    (nonneg : ∀ i, 0 ≤ q i) (mass : ∑ i, q i ≤ 1)
    (support : ∀ i, q i = 0 → t i = 0) :
    (∑ i, |t i|)^2 ≤ ∑ i, t i ^ 2 / q i := by
  let m := ∑ i, |t i|
  have each (i : I) : (2*m)*|t i| ≤ t i ^ 2 / q i + m^2 * q i := by
    rcases (nonneg i).eq_or_lt with h | h
    · simp [support i h.symm, ← h]
    rw [← sub_le_iff_le_add, le_div_iff₀ h]
    nlinarith [sq_nonneg (|t i| - m*q i), sq_abs (t i)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at total
  change 2*m*m ≤ _ at total
  change m^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left mass (sq_nonneg m)]

#print axioms single_atom_price
end SingleHistoryPrice
