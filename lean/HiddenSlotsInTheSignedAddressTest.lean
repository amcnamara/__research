import Mathlib

namespace HiddenSlotsInTheSignedAddressTest
open Finset

/-- A mask surviving the coin average is zero on every inactive slot.
A projection onto pivot coordinates is injective on all masks in the
space. On the surviving set one can forget the inactive pivots too. -/
theorem livePivots {P X : Type} [Fintype P] [Fintype X]
    (mask : X → P → Bool) (live : Finset P)
    (inj : Function.Injective mask)
    (zero : ∀ x i, i ∉ live → mask x i = false) :
    Fintype.card X ≤ 2 ^ live.card := by
  classical
  let enc : X → ↥live → Bool := fun x i => mask x i.val
  have hinj : Function.Injective enc := by
    intro x y h
    apply inj
    funext i
    by_cases e : i ∈ live
    · exact congrFun h ⟨i,e⟩
    · rw [zero x i e, zero y i e]
  simpa using Fintype.card_le_of_injective enc hinj

/-- Conditional on the shift between two independent uniform slots,
the left slot is still uniform. The proof is a counting bijection and
does not assume odd order. -/
theorem shiftedSlot (A : Type) [Fintype A] [AddGroup A] [DecidableEq A]
    (d : A) (f : A → ℝ) :
    (∑ p : {p : A × A // p.2 - p.1 = d}, f p.val.1) =
      ∑ a : A, f a := by
  let e : {p : A × A // p.2 - p.1 = d} ≃ A :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨(a,d+a),add_sub_cancel_right d a⟩
      left_inv := by
        intro p
        apply Subtype.ext
        exact Prod.ext rfl (sub_eq_iff_eq_add.mp p.property).symm
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ f (fun _ => rfl)

/-- Single-group exponential moment. Multiply over the groups of a
matching to bound the tail by exp(total expected hits) times 2^(-t). -/
theorem hitMoment {A : Type} [Fintype A]
    (p : A → ℝ) (m : ℝ) (mass : ∑ a, p a = 1)
    (f : A → ℝ) (cover : ∑ a, p a * f a ≤ m) :
    ∑ a, p a * (1+f a) ≤ Real.exp m := by
  simp_rw [mul_add,mul_one]
  rw [sum_add_distrib,mass]
  linarith [Real.add_one_le_exp m]

/-- Adaptive choice of the changed code bits. The successful event
only needs to be covered by subsets. No change label was fixed before
sampling all the inputs. -/
theorem changedBits {X : Type} [Fintype X] {J : ℕ}
    (p : X → ℝ) (hn : ∀ x, 0 ≤ p x)
    (good : X → ℝ) (hit : X → (Fin J → Bool) → ℝ) (b : ℝ)
    (cover : ∀ x, good x ≤ ∑ s, hit x s)
    (budget : ∀ s, ∑ x, p x * hit x s ≤ b) :
    ∑ x, p x * good x ≤ 2^J * b := by
  calc
    _ ≤ ∑ x, p x * ∑ s, hit x s :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cover x) (hn x)
    _ = ∑ s, ∑ x, p x * hit x s := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _s : Fin J → Bool, b := sum_le_sum fun s _ => budget s
    _ = _ := by simp

#print axioms livePivots
#print axioms shiftedSlot
#print axioms hitMoment
#print axioms changedBits
end HiddenSlotsInTheSignedAddressTest
