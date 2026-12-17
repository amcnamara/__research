import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
A tuple of rectangles uses m i occurrences of each independent sign.
The joint weight can couple all blocks but cannot read the signs.
All sums are unnormalized.
-/
namespace AddressRectangles

open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def entry (m : ℕ) (s : Bool) : ℝ := if s then (-1 : ℝ)^m else 1

def value (m : I → ℕ) (s : I → Bool) : ℝ :=
  ∏ i, entry (m i) (s i)

theorem nonneg (m : I → ℕ) : 0 ≤ ∑ s : I → Bool, value m s := by
  have unit (r : ℕ) : (-1 : ℝ)^r = 1 ∨ (-1 : ℝ)^r = -1 := by
    induction r with
    | zero => exact Or.inl (pow_zero _)
    | succ r ih =>
      rw [pow_succ]
      rcases ih with e | e <;> simp [e]
  unfold value
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => entry (m i) b)]
  apply prod_nonneg
  intro i _
  rw [show (univ : Finset Bool) = {true, false} by decide,
    sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton]
  simp only [entry, if_true, Bool.false_eq_true, if_false]
  rcases unit (m i) with e | e <;> linarith

theorem drop_joint_weight (m : J → I → ℕ) (w : J → ℝ)
    (h : ∀ j, w j ≤ 1) :
    (∑ s : I → Bool, ∑ j, w j * value (m j) s) ≤
      ∑ s : I → Bool, ∑ j, value (m j) s := by
  rw [sum_comm, sum_comm (f := fun s j => value (m j) s)]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact mul_le_of_le_one_left (nonneg _) (h j)

#print axioms nonneg
#print axioms drop_joint_weight
end AddressRectangles
