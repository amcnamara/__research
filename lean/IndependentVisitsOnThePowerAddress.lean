import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

/-! For a set of Walsh patterns distinguished on a list of visits,
charge the other coordinates at the maximum squared coefficient.
The hypothesis on the projection is deterministic. -/

namespace IndependentVisits

open Finset

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem occupied (c : A → ℚ) (ρ : ℚ) (nn : 0 ≤ ρ)
    (large : ∀ a, c a ^ 2 ≤ ρ) (energy : ∑ a, c a ^ 2 ≤ 1)
    (u : Finset (I → A)) (s : Finset I)
    (inj : Set.InjOn (fun x : I → A => fun i : ↥s => x i) u) :
    ∑ x ∈ u, ∏ i, c (x i) ^ 2 ≤ ρ ^ (Fintype.card I - s.card) := by
  classical
  let p := fun x : I → A => fun i : ↥s => x i
  let value := fun z : ↥s → A => ∏ i : ↥s, c (z i) ^ 2
  have E : ∑ z, value z ≤ 1 := by
    unfold value
    rw [← Fintype.prod_sum (fun (_ : ↥s) (a : A) => c a ^ 2)]
    exact prod_le_one (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => energy)
  have m : ∑ x ∈ u, value (p x) ≤ 1 := by
    rw [← sum_image (f := value) (g := p) inj]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => sq_nonneg _)) E
  calc
    _ ≤ ∑ x ∈ u, value (p x) * ρ ^ (Fintype.card I - s.card) := by
      apply sum_le_sum
      intro x _
      rw [← prod_mul_prod_compl s]
      have h : (∏ i ∈ s, c (x i) ^ 2) = value (p x) := by
        rw [← prod_attach]
        rfl
      rw [h]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => sq_nonneg _)
      rw [← card_compl, ← prod_const]
      exact prod_le_prod (fun _ _ => sq_nonneg _) (fun _ _ => large _)
    _ = (∑ x ∈ u, value (p x)) * ρ ^ (Fintype.card I - s.card) := by rw [sum_mul]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right m (pow_nonneg nn (Fintype.card I - s.card))

#print axioms occupied

end IndependentVisits
