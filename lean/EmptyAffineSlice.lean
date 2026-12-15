import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace EmptyAffineSlice

/-- c is the chance of a constant restriction before conditioning.
    u is the mass of dependent forms. h is conditional empty probability. -/
theorem charge (c u h p f e : ℝ)
    (hh : h ≤ 1/2) (hu : u ≤ p + e)
    (hc : c = u + (1-u)*(2*h))
    (hf : f ≤ c+e) (prod : 0 ≤ h*e) :
    f ≤ (2-p) - (2-2*p)*(1-h) + 2*e := by
  have k : 0 ≤ 1-2*h := by linarith
  linarith [mul_le_mul_of_nonneg_right hu k]

/-- The terminal potential is one on live leaves and zero on empty ones. -/
theorem telescope (d : ℕ) (cost potential err : ℕ → ℝ)
    (step : ∀ j < d, cost j ≤ potential j - potential (j+1) + err j)
    (last : cost d = potential d) :
    (∑ j ∈ Finset.range (d+1), cost j) ≤ potential 0 + ∑ j ∈ Finset.range d, err j := by
  have partialSum (i : ℕ) (hi : i ≤ d) :
      (∑ j ∈ Finset.range i, cost j) + potential i ≤
        potential 0 + ∑ j ∈ Finset.range i, err j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [step i hi, ih (Nat.le_of_succ_le hi)]
  rw [Finset.sum_range_succ,last]
  exact partialSum d le_rfl

#print axioms charge
#print axioms telescope
end EmptyAffineSlice
