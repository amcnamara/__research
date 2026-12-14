import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OnePivotInAnExponentialMoment

-- The other pivot weights are absorbed into the sector state norms x.
-- c i j is the real inner product with the skew interaction from j to i.
theorem speed {I : Type} [Fintype I] (x w : I → ℝ) (c : I → I → ℝ)
    (e : ℝ) (he : 0 ≤ e)
    (skew : ∀ i j, c i j = -c j i)
    (rate : ∀ i j, i ≠ j → c i j ≤ e*x i*x j)
    (bounds : ∀ i, 1/2 ≤ w i ∧ w i ≤ 1) :
    2 * ∑ i, w i * ∑ j, c i j ≤
      2 * Fintype.card I * e * ∑ i, w i * (x i)^2 := by
  have sym : (∑ i, ∑ j, w j*c i j) = -(∑ i, ∑ j, w i*c i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [skew j i, mul_neg]
  have step (i j : I) :
      w i*c i j - w j*c i j ≤ e*(w i*(x i)^2+w j*(x j)^2) := by
    have lo : 0 ≤ e*(w i*(x i)^2+w j*(x j)^2) := by
      apply mul_nonneg he
      exact add_nonneg (mul_nonneg (by linarith [(bounds i).1]) (sq_nonneg _))
        (mul_nonneg (by linarith [(bounds j).1]) (sq_nonneg _))
    by_cases same : i=j
    · subst j; simpa using lo
    have h : x i*x j ≤ w i*(x i)^2+w j*(x j)^2 := by
      nlinarith [sq_nonneg (x i-x j),
        mul_le_mul_of_nonneg_right (bounds i).1 (sq_nonneg (x i)),
        mul_le_mul_of_nonneg_right (bounds j).1 (sq_nonneg (x j))]
    have a := mul_le_mul_of_nonneg_left h he
    rcases le_total 0 (c i j) with h₁|h₁
    · have h₂ : w i-w j ≤ 1 := by linarith [(bounds i).2,(bounds j).1]
      nlinarith [rate i j same, mul_le_mul_of_nonneg_right h₂ h₁]
    · have h₂ : w j-w i ≤ 1 := by linarith [(bounds j).2,(bounds i).1]
      nlinarith [skew i j, rate j i (Ne.symm same),
        mul_le_mul_of_nonneg_right h₂ (neg_nonneg.mpr h₁)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => step i j))
  simp only [Finset.sum_sub_distrib, sym] at total
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at total
  linarith

#print axioms speed
end OnePivotInAnExponentialMoment
