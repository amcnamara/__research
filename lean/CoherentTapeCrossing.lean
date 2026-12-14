import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! What a charged transcript can do to a single input truncation. -/
namespace CoherentTapeCrossing

open Finset Matrix

variable {F L R L' R' I : Type} [Field F]
  [Fintype R] [Fintype R']

private theorem rank_subadd (A B : Matrix L R F) :
    (A+B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, (Matrix.add_mulVec A B x).symm⟩
  exact (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- For a fixed classical record, sum the product maps coherently.
    A transfer of q binary wires indexes at most 2^q terms. -/
theorem crossing [Fintype L] (T : Matrix L R F) (s : Finset I)
    (A : I → Matrix L' L F) (B : I → Matrix R R' F) :
    (∑ i ∈ s, A i * T * B i).rank ≤ s.card * T.rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_not_mem hi, Nat.add_mul, one_mul, Nat.add_comm]
    exact (rank_subadd _ _).trans (Nat.add_le_add
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ih)

/-- Each represented label has total leverage at least ρ. Each prefix row
    covers at most M labels over every earlier syndrome simultaneously. -/
theorem count_labels {X Y : Type} (rows : Finset X) (labels : Finset Y)
    (w : X → ℝ) (covers : X → Y → Prop) [∀ x y, Decidable (covers x y)]
    (ρ M : ℝ) (hw : ∀ x ∈ rows, 0 ≤ w x)
    (heavy : ∀ y ∈ labels, ρ ≤ ∑ x ∈ rows, if covers x y then w x else 0)
    (sparse : ∀ x ∈ rows, ((labels.filter (covers x)).card : ℝ) ≤ M) :
    labels.card * ρ ≤ M * ∑ x ∈ rows, w x := by
  calc
    (labels.card : ℝ) * ρ = ∑ _ ∈ labels, ρ := by simp
    _ ≤ ∑ y ∈ labels, ∑ x ∈ rows, if covers x y then w x else 0 :=
      sum_le_sum heavy
    _ ≤ M * ∑ x ∈ rows, w x := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sparse x hx) (hw x hx)

#print axioms crossing
#print axioms count_labels
end CoherentTapeCrossing
