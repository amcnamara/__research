import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Tests on a sender channel induced by supported tagged exchange vectors.
'cross' uses the two opposite superpositions, 'equal' is the same diagonal
receiver block on two possibly differently signed exchange vectors. -/

namespace TaggedExchangeSupport
open Matrix

variable {K A I V : Type*} [Field K] [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [AddCommGroup V] [Module K V]

abbrev Port (A I : Type*) := A × I

def entry (T : Matrix (Port A I) (Port A I) K →ₗ[K] V)
    (r s : Port A I) : V := T (stdBasisMatrix r s 1)

theorem traceMap (T : Matrix (Port A I) (Port A I) K →ₗ[K] V)
    (a₀ : A) (i₀ : I)
    (off : ∀ r s, r ≠ s → entry T r s = 0)
    (cross : ∀ a i j, i ≠ j →
      entry T (a,i) (a,i) - entry T (a,i) (a,j)
      + entry T (a,j) (a,i) - entry T (a,j) (a,j) = 0)
    (equal : ∀ a b i, entry T (a,i) (a,i) = entry T (b,i) (b,i))
    (X : Matrix (Port A I) (Port A I) K) :
    T X = X.trace • entry T (a₀,i₀) (a₀,i₀) := by
  have diagEq (r : Port A I) : entry T r r = entry T (a₀,i₀) (a₀,i₀) := by
    obtain ⟨a,i⟩ := r
    rw [equal a a₀ i]
    by_cases h : i = i₀
    · rw [h]
    have s := cross a₀ i i₀ h
    rw [off (a₀,i) (a₀,i₀) (fun e => h (congrArg Prod.snd e)),
        off (a₀,i₀) (a₀,i) (fun e => h (congrArg Prod.snd e.symm)),
        sub_zero, add_zero, sub_eq_zero] at s
    exact s
  have act (r s : Port A I) :
      T (stdBasisMatrix r s (X r s)) = X r s • entry T r s := by
    simp only [entry, ← map_smul, smul_stdBasisMatrix, smul_eq_mul, mul_one]
  calc
    T X = T (∑ r, ∑ s, stdBasisMatrix r s (X r s)) :=
        congrArg T (matrix_eq_sum_stdBasisMatrix X)
    _ = ∑ r, X r r • entry T (a₀,i₀) (a₀,i₀) := by
      simp only [map_sum, act]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_eq_single r, diagEq]
      · intro s _ hrs
        rw [off _ _ (Ne.symm hrs), smul_zero]
      · simp
    _ = X.trace • entry T (a₀,i₀) (a₀,i₀) := by
      simp only [Matrix.trace, diag_apply, Finset.sum_smul]

end TaggedExchangeSupport
#print axioms TaggedExchangeSupport.traceMap
