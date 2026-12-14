import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CubicTreeLayers
open Finset

/-- A connected ball of v vertices in a subcubic tree has at most v+2
boundary edges. Expanding one level adds at most this many vertices plus
the vertices newly reached by zero length edges. -/
theorem ball (K : ℕ) (v : ℕ → ℕ) (base : v 0 ≤ K+1)
    (step : ∀ i, v (i+1) ≤ 2*v i + K+2) (d : ℕ) :
    v d + K + 2 ≤ 2^d * (2*K+3) := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    rw [pow_succ]
    nlinarith [step d]

/-- Obtain one affordable radius. F excludes the one recurring anchor. -/
theorem affordable {E : Type} [Fintype E] [DecidableEq E] (L K : ℕ) (pos : 0 < L)
    (v : ℕ → ℕ) (base : v 0 ≤ K+1) (step : ∀ i, v (i+1) ≤ 2*v i + K+2)
    (F : Fin L → Finset E) (w : E → ℕ) (hd : (univ : Finset (Fin L)).toSet.PairwiseDisjoint F) :
    ∃ i : Fin L, v i.val + 2 ≤ 2^L * (K+2) ∧
         L * (∑ e ∈ F i, w e) ≤ ∑ e, w e := by
  have budget : (∑ i : Fin L, ∑ e ∈ F i, w e) ≤ ∑ e, w e := by
    rw [← sum_biUnion hd]
    exact sum_le_sum_of_subset (subset_univ _)
  have bound : (∑ i : Fin L, L * (∑ e ∈ F i, w e)) ≤
      ∑ _i : Fin L, ∑ e, w e := by
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_left L budget
  obtain ⟨i, _, pay⟩ := exists_le_of_sum_le
    (show (univ : Finset (Fin L)).Nonempty from ⟨⟨0,pos⟩, mem_univ _⟩) bound
  refine ⟨i, ?_, pay⟩
  have power : 2^(i.val+1) ≤ 2^L := Nat.pow_le_pow_right (by omega) i.isLt
  have h := Nat.mul_le_mul_right (K+2) power
  rw [pow_succ] at h
  nlinarith [ball K v base step i.val]

#print axioms ball
#print axioms affordable
end CubicTreeLayers
