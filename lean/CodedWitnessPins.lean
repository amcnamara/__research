import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CodedWitness

noncomputable def weak {ι : Type*} [Fintype ι] (mass : List ι → ℝ) (r : ℝ) :
    ℕ → List ι → ℝ
  | 0, _ => 1
  | m+1, s =>
    if ∑ i : ι, mass (i :: s) ≤ Fintype.card ι * r * mass s
    then ∑ i : ι, weak mass r m (i :: s)
    else 0

theorem survival {ι : Type*} [Fintype ι] (mass : List ι → ℝ) (p r : ℝ)
    (hp : 0 ≤ p) (always : ∀ s, p ≤ mass s) (hr : 0 ≤ r) (m : ℕ) (s : List ι) :
    p * weak mass r m s ≤ (Fintype.card ι * r) ^ m * mass s := by
  have hc : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  induction m generalizing s with
  | zero => simpa [weak] using always s
  | succ m ih =>
    rw [weak]
    split
    next h =>
      calc
        _ = ∑ i : ι, p * weak mass r m (i :: s) := Finset.mul_sum _ _ _
        _ ≤ ∑ i : ι, (Fintype.card ι * r) ^ m * mass (i :: s) :=
          Finset.sum_le_sum (fun i _ => ih (i :: s))
        _ = (Fintype.card ι * r) ^ m * ∑ i : ι, mass (i :: s) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ (Fintype.card ι * r) ^ m * (Fintype.card ι * r * mass s) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg (mul_nonneg hc hr) m)
        _ = _ := by ring
    next =>
      rw [mul_zero]
      exact mul_nonneg (pow_nonneg (mul_nonneg hc hr) _) (le_trans hp (always _))

#print axioms survival
end CodedWitness
