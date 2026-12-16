import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
Extrapolate a low-support weighted character on independent out-stars.
All nonconstant even-in-offset terms have zero constant coefficient in the
deformation parameter. The no-change term is a rational function with a
pole strictly below the first node. It survives with a positive multiplier.
-/
namespace SignedWalshStars
open Finset Polynomial
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι → ℝ}

/-- After pairing offsets, the rational factor turns the extrapolation rows
at zero into ordinary interpolation rows at the pole. -/
theorem rational (ha : Set.InjOn a s) (hs : s.Nonempty)
    {w : ℝ} (hw : ∀ i ∈ s, w < a i) :
    ∑ i ∈ s, (Lagrange.basis s a i).eval 0 * (a i / (a i - w)) =
      ∏ j ∈ s, a j / (a j - w) := by
  have hb : ∑ i ∈ s, (Lagrange.basis s a i).eval w = 1 := by
    rw [← Polynomial.eval_finset_sum, Lagrange.sum_basis ha hs, eval_one]
  calc
    _ = ∑ i ∈ s, (Lagrange.basis s a i).eval w * (∏ j ∈ s, a j / (a j - w)) := by
      apply sum_congr rfl
      intro i hi
      rw [← prod_erase_mul _ _ hi, ← mul_assoc]
      congr 1
      rw [Lagrange.basis, eval_prod, eval_prod, ← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have h : a j - w ≠ 0 := (sub_pos.mpr (hw _ (mem_of_mem_erase hj))).ne'
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
      rw [mul_assoc, show w - a j = -(a j - w) by ring, neg_mul,
        mul_div_cancel₀ _ h, zero_sub]
    _ = _ := by rw [← sum_mul, hb, one_mul]

theorem survives (ha : Set.InjOn a s) (hs : s.Nonempty)
    {w : ℝ} (hn : 0 ≤ w) (hw : ∀ i ∈ s, w < a i)
    {p : ℝ[X]} (hp : p.degree < s.card) (hz : p.eval 0 = 0) :
    1 ≤ ∑ i ∈ s, (Lagrange.basis s a i).eval 0 * (a i / (a i - w) + p.eval (a i)) := by
  have he := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate ha hp)
  simp only [hz, Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C] at he
  simp only [mul_add, sum_add_distrib, rational ha hs hw]
  rw [show (∑ i ∈ s, (Lagrange.basis s a i).eval 0 * p.eval (a i)) = 0 by
        simpa only [mul_comm] using he.symm, add_zero]
  clear he hz hp p hs ha
  induction s using Finset.induction_on with
  | empty => simp
  | insert a' s h ih =>
      rw [prod_insert h]
      have hg := hw a' (mem_insert_self _ _)
      exact one_le_mul_of_one_le_of_one_le
        ((one_le_div (sub_pos.mpr hg)).mpr (sub_le_self _ hn))
        (ih fun i hi => hw i (mem_insert_of_mem hi))

theorem density {s bad single both edges : ℕ}
    (sweep : s ≤ bad + single + both)
    (targets : single ≤ 2*(both+bad))
    (used : single + 2*both ≤ edges)
    (sparse : 4*edges ≤ 5*s) : s ≤ 24*bad := by
  omega

#print axioms rational
#print axioms survives
#print axioms density
end SignedWalshStars
