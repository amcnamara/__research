import Mathlib.Tactic

namespace RemotePrismException
open Finset

/-- The first coordinate of the image records the occupied subset of up to
    four neighbors of a unit site. The second is the resulting occupied word.
    The input weights may be scaled to integers by a common denominator. -/
theorem vacancy_step {α β : Type*} (empty : Finset α) (used : Finset β)
    (w : α → ℕ) (v : β → ℕ) (f : α → Fin 16 × β)
    (hf : Set.InjOn f ↑empty)
    (mem : ∀ x ∈ empty, (f x).2 ∈ used)
    (pay : ∀ x ∈ empty, w x ≤ v (f x).2) :
    17 * ∑ x ∈ empty, w x ≤ 16 * ((∑ x ∈ empty, w x) + ∑ y ∈ used, v y) := by
  classical
  have sub : empty.image f ⊆ (univ : Finset (Fin 16)) ×ˢ used := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _, mem x hx⟩
  have bound : (∑ x ∈ empty, w x) ≤ 16 * ∑ y ∈ used, v y := by
    calc
      _ ≤ ∑ x ∈ empty, v (f x).2 := sum_le_sum pay
      _ = ∑ p ∈ empty.image f, v p.2 := by rw [sum_image hf]
      _ ≤ ∑ p ∈ (univ : Finset (Fin 16)) ×ˢ used, v p.2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp [sum_product]
  omega

/-- The retained vertices are conditioned in sequence. No factorization
    of the joint vacancy into unconditional marginal vacancies is needed. -/
theorem vacancy_product (p : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 17*p (i+1) ≤ 16*p i) :
    17^n * p n ≤ 16^n * p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    calc
      _ = 17^n * (17 * p (n+1)) := by ring
      _ ≤ 17^n * (16 * p n) := Nat.mul_le_mul_left _ (step n (by omega))
      _ = 16 * (17^n * p n) := by ring
      _ ≤ 16 * (16^n * p 0) := Nat.mul_le_mul_left _ prev
      _ = _ := by ring

#print axioms vacancy_step
#print axioms vacancy_product
end RemotePrismException
