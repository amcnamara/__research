import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One rectangular likelihood after fixing the directions outside a test set.
We can complete the two coordinates separately, including at an input
outside the single-intersection promise.
-/
namespace ThreeSitesOfAPlantedTable
open Finset

theorem paste (w M x y e : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hx : w - e ≤ x) (hy : w - e ≤ y)
    (prod : x * y = w * M) : w ≤ M + 2 * e := by
  by_contra! fail
  have hw : 0 < w := by linarith
  have h0 : 0 ≤ w - e := by linarith
  have h := mul_le_mul hx hy h0 (le_trans h0 hx)
  nlinarith [sq_nonneg e]

theorem third (u v w A B x y e : ℝ)
    (ha : u ≤ A + 2 * e) (hb : v ≤ B + 2 * e)
    (hn : 0 ≤ x) (hn' : 0 ≤ y)
    (hx : x ≤ w + e) (hy : y ≤ w + e)
    (prod : x * y = A * B) : min u v ≤ w + 3 * e := by
  by_contra! h
  have hu : x < A := by linarith [min_le_left u v]
  have hv : y < B := by linarith [min_le_right u v]
  have h1 := mul_le_mul_of_nonneg_right hu.le hn'
  have h2 := mul_lt_mul_of_pos_left hv (lt_of_le_of_lt hn hu)
  linarith

variable {I : Type*} [Fintype I]

theorem signed (w s : I → ℝ) (a b : I) (M e : ℝ)
    (hw : 0 ≤ w b) (he : 0 ≤ e)
    (hs : ∀ i, |s i| = 1)
    (hi : ∀ i, w i ≤ w a) (lo : ∀ i, w b ≤ w i)
    (top : w a ≤ M + 2 * e)
    (pair : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (w i) (w j) ≤ w k + 3 * e) :
    |∑ i, s i * w i| ≤ w b * |∑ i, s i| + M + 3 * Fintype.card I * e := by
  classical
  have diff (i : I) : |s i * (w i - w b)| ≤ (if i = a then M else 0) + 3*e := by
    rw [abs_mul, hs, one_mul, abs_of_nonneg (sub_nonneg.mpr (lo i))]
    split
    · subst i
      linarith
    · rename_i ia
      by_cases ib : i = b
      · subst i
        linarith
      by_cases ab : a = b
      · rw [ab] at hi
        linarith [hi i]
      have t := pair i a b ia ib ab
      rw [min_eq_left (hi i)] at t
      linarith
  have full : ∑ i, s i * w i = w b * ∑ i, s i + ∑ i, s i * (w i - w b) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [full]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw]
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => diff i))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, nsmul_eq_mul] at h
  linarith

#print axioms paste
#print axioms third
#print axioms signed
end ThreeSitesOfAPlantedTable
