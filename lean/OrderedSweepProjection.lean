import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace OrderedSweepProjection

/-- Every history has one final left state and, by reversibility of the
    right update at that history, one guess that reaches the right end. -/
theorem path_sum {X L R : Type} [Fintype X] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (last : X → L) (step : X → Equiv.Perm R)
    (weight : X → ℂ) (right : R) :
    (∑ l, ∑ r, ∑ x, if last x = l ∧ step x r = right then weight x else 0) =
    ∑ x, weight x := by
  simp_rw [show ∀ l r x, (last x = l ∧ step x r = right) ↔
      (last x = l ∧ r = (step x).symm right) from
      fun _ _ x => and_congr_right' (step x).apply_eq_iff_eq_symm_apply]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := R)) (t := Finset.univ (α := X))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_and]

private theorem scalar {L : Type} [Fintype L] (v : L → ℝ) :
    (∑ a, v a)^2 ≤ Fintype.card L * ∑ a, (v a)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) v

theorem projected_coverage {L R : Type} [Fintype L] [Fintype R]
    (v : L → R → ℂ) (right : R) :
    Complex.normSq (∑ a, v a right) ≤
      Fintype.card L * ∑ a, ∑ b, Complex.normSq (v a b) := by
  classical
  calc
    _ ≤ (Fintype.card L : ℝ) * ∑ a, Complex.normSq (v a right) := by
      simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, ← pow_two,
        Finset.sum_add_distrib, mul_add]
      exact add_le_add (scalar _) (scalar _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      exact Finset.single_le_sum (f := fun b => Complex.normSq (v a b))
        (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ right)

#print axioms path_sum
#print axioms projected_coverage
end OrderedSweepProjection
