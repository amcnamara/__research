import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
For a dense implication across fields, sample one representative of
each syndrome in each independent block. A term missing one block has
the same sum on every total syndrome. Thus a polynomial vanishing
on the requested fiber cannot have a nonzero leading coefficient on
a set of separate coordinates.
-/

namespace DenseImplicationsOnOldMeasurements

open Finset

variable {I G K X : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
  [DecidableEq G] [Field K] [Fintype X]

noncomputable section

def total (y : I → G) : G := ∑ i, y i

def onTotal (w : G) (f : (I → G) → K) :=
  ∑ y : I → G, if total y = w then f y else 0

theorem fixedSum (w z : G) (f : (I → G) → K) (i : I)
    (miss : ∀ u v : I → G, (∀ j, j ≠ i → u j = v j) → f u = f v) :
    onTotal w f = onTotal z f := by
  classical
  let r : I → G := fun j => if j = i then z - w else 0
  have hr : total r = z - w := by simp [total, r]
  let e : Equiv (I → G) (I → G) := {
    toFun := fun u => u + r
    invFun := fun u => u - r
    left_inv := fun _ => add_sub_cancel_right _ _
    right_inv := fun _ => sub_add_cancel _ _ }
  unfold onTotal
  refine Fintype.sum_equiv e _ _ ?_
  intro u
  have hf : f u = f (e u) := by
    apply miss
    intro j h
    change u j = u j + r j
    simp [r, h]
  have hv : total (e u) = total u + (z - w) := by
    change (∑ j, (u j + r j)) = _
    rw [sum_add_distrib]
    change total u + total r = _
    rw [hr]
  have hc : total (e u) = z ↔ total u = w := by
    have e0 : w + (z - w) = z := by abel
    rw [hv]
    constructor
    · intro eq
      exact add_right_cancel (eq.trans e0.symm)
    · intro eq
      rw [eq, e0]
  simp only [hc, hf]

theorem freeSum (w : G) (a : I → (I → G) → K)
    (miss : ∀ i, ∀ u v : I → G, (∀ j, j ≠ i → u j = v j) → a i u = a i v)
    (zero : ∀ y : I → G, total y = w → ∑ i, a i y = 0) :
    ∑ y : I → G, ∑ i, a i y = 0 := by
  classical
  have each (z : G) : ∑ i, onTotal z (a i) = 0 := by
    simp_rw [fun i => fixedSum z w (a i) i (miss i)]
    unfold onTotal
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    by_cases h : total y = w
    · simpa [h] using zero y h
    · simp [h]
  rw [sum_comm]
  calc
    _ = ∑ z : G, ∑ i, onTotal z (a i) := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      unfold onTotal
      conv_rhs => rw [sum_comm]
      simp
    _ = 0 := sum_eq_zero fun z _ => each z

theorem coefficient (a : X → I → (I → G) → K) (w : X → G) (sign : X → K) (c : K)
    (miss : ∀ x i, ∀ u v : I → G, (∀ j, j ≠ i → u j = v j) → a x i u = a x i v)
    (zero : ∀ x, ∀ y : I → G, total y = w x → ∑ i, a x i y = 0)
    (lead : ∀ y, (∑ x, sign x * ∑ i, a x i y) = c)
    (units : (Fintype.card G : K) ≠ 0) : c = 0 := by
  classical
  have eq : (∑ y : I → G, ∑ x, sign x * ∑ i, a x i y) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← mul_sum, freeSum (w x) (a x) (miss x) (zero x), mul_zero]
  simp_rw [lead] at eq
  simpa [Fintype.card_fun, nsmul_eq_mul, units] using eq

#print axioms fixedSum
#print axioms freeSum
#print axioms coefficient

end
end DenseImplicationsOnOldMeasurements
