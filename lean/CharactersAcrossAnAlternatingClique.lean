import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CharactersAcrossAnAlternatingClique

variable {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω] [DecidableEq I]

/-- Average one character over all congruence images of a constant-rank
    clique. The diagonal and the off-diagonal sums are unnormalized. -/
theorem clique (w : I → Ω → ℤ) (A B : ℤ)
    (h : ∀ i j, ∑ g, w i g * w j g = if i = j then A else B) :
    0 ≤ A + ((Fintype.card I : ℤ) - 1) * B := by
  have row (i : I) : (∑ j, ∑ g, w i g * w j g) =
      A + ((Fintype.card I : ℤ) - 1) * B := by
    have aux (j : I) : (if i = j then A else B) =
        B + if i = j then A - B else 0 := by
      by_cases hi : i = j <;> simp [hi]
    simp_rw [h, aux]
    simp [Finset.sum_add_distrib]
    ring
  have H : 0 ≤ ∑ i, ∑ j, ∑ g, w i g * w j g := by
    have cross (i : I) : (∑ j, ∑ g, w i g * w j g) =
        ∑ g, w i g * (∑ j, w j g) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    simp_rw [cross]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun g _ => ?_
    rw [← Finset.sum_mul]
    exact mul_self_nonneg _
  simp_rw [row] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  have hI : (0 : ℤ) < Fintype.card I := Int.ofNat_pos.mpr Fintype.card_pos
  by_contra! hn
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg hI hn)

/-- Transfer from the two alternating sums in dimensions two smaller.
    The two weighted errors fit the same target T. -/
theorem combine {R P A B x c w T U V : ℚ}
    (ar : -A ≤ U * R) (ap : -B ≤ V * P)
    (a0 : 0 ≤ A) (b0 : 0 ≤ B)
    (x0 : 0 ≤ x) (c0 : 0 ≤ c) (w0 : 0 ≤ w) (t0 : 0 ≤ T)
    (ht : T ≤ U) (hw : T * w ≤ c * V) :
    -(x*A + c*B) ≤ T * (x*R + w*P) := by
  have left : -A ≤ T*R := by
    rcases le_total 0 R with h|h
    · exact (neg_nonpos.mpr a0).trans (mul_nonneg t0 h)
    · exact ar.trans (mul_le_mul_of_nonpos_right ht h)
  have right : -(c*B) ≤ T*w*P := by
    rcases le_total 0 P with h|h
    · exact (neg_nonpos.mpr (mul_nonneg c0 b0)).trans
        (mul_nonneg (mul_nonneg t0 w0) h)
    · have g := mul_le_mul_of_nonneg_left ap c0
      have h' := mul_le_mul_of_nonpos_right hw h
      linarith
  have l := mul_le_mul_of_nonneg_left left x0
  linarith

#print axioms clique
#print axioms combine
end CharactersAcrossAnAlternatingClique
