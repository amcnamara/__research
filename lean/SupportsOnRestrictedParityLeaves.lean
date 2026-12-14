import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/- Every participating coordinate in the surviving subspace can be flipped
   by translation. Its support union is bounded by twice its maximum weight. -/
namespace SupportsOnRestrictedParityLeaves

open Finset

variable {V I : Type} [Fintype V] [Fintype I]

theorem half (f : V → ℕ) (flip : Equiv.Perm V)
    (opposite : ∀ v, f v + f (flip v) = 1) :
    2 * (∑ v, f v) = Fintype.card V := by
  have permute : ∑ v, f (flip v) = ∑ v, f v := Equiv.sum_comp flip f
  have h := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => opposite v)
  rw [sum_add_distrib, permute] at h
  simpa [two_mul] using h

theorem smallUnion [Nonempty V] (d : ℕ) (entry : I → V → ℕ)
    (flip : I → Equiv.Perm V)
    (opposite : ∀ i v, entry i v + entry i (flip i v) = 1)
    (short : ∀ v, ∑ i, entry i v ≤ d) :
    Fintype.card I ≤ 2*d := by
  have support := sum_le_sum (s := (univ : Finset V)) (fun v _ => short v)
  have count : ∑ i, 2 * (∑ v, entry i v) =
      ∑ _ : I, Fintype.card V :=
    sum_congr rfl (fun i _ => half (entry i) (flip i) (opposite i))
  rw [← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at count
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at support
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
  rw [← count]
  nlinarith

#print axioms half
#print axioms smallUnion

end SupportsOnRestrictedParityLeaves
