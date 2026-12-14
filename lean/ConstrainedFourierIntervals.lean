import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ConstrainedFourier

theorem split_weight {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    (∑ i, (x i + y i)^2) + (∑ i, (x i - y i)^2) =
    2 * (∑ i, ((x i)^2 + (y i)^2)) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem round_conditional_cdf {ι : Type*} [Fintype ι] (p f g : ι → ℝ)
    (a δ h : ℝ) (mass : ∑ i, p i = 1)
    (nonneg : ∀ i, 0 ≤ p i) (lower : ∀ i, f i ≤ g i)
    (upper : ∀ i, g i ≤ f i + a)
    (down : ∑ i, p i * g i ≤ h) (bin : h ≤ (∑ i, p i * g i) + δ) :
    (∑ i, p i * f i) ≤ h ∧ h ≤ (∑ i, p i * f i) + a + δ := by
  constructor
  · exact le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (lower i) (nonneg i))) down
  · have hh : (∑ i, p i * g i) ≤ ∑ i, p i * (f i + a) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (upper i) (nonneg i))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul] at hh
    linarith

#print axioms split_weight
#print axioms round_conditional_cdf
end ConstrainedFourier
