import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Each block can use the polynomial ring over the binary field.
The collision criterion refers to whole input rows, not individual bits. -/

namespace ReservedProduct

open Finset

variable {I R : Type*} [Fintype I] [DecidableEq I]
  [CommRing R] [IsDomain R]

def corners (x : I → Bool → R) : R :=
  ∑ c : I → Bool, ∏ i, x i (c i)

theorem criterion (two : ∀ v : R, v + v = 0) (x : I → Bool → R) :
    corners x = 0 ↔ ∃ i, x i false = x i true := by
  have char (u v : R) : u + v = 0 ↔ u = v := by
    rw [← two v]
    exact add_right_cancel_iff
  unfold corners
  rw [← Fintype.prod_sum x]
  rw [Finset.prod_eq_zero_iff]
  simp only [mem_univ, true_and]
  apply exists_congr
  intro i
  simpa [char] using (eq_comm (a := x i true) (b := x i false))

variable {Q T : Type*} [Fintype Q] [Fintype T]

/-- The weight may depend jointly on the whole hidden input and all frozen
information. The reserved coefficients must not enter that weight. -/
theorem signed_bound (two : ∀ v : R, v + v = 0) (x : T → I → Bool → R)
    (w : T → ℝ) (s : Q → R → ℝ)
    (cancel : ∀ r, r ≠ 0 → ∑ q, s q r = 0)
    (bounded : ∀ q t, w t * s q (corners (x t)) ≤ 1)
    (bad : Finset T)
    (cover : ∀ t, (∃ i, x t i false = x t i true) → t ∈ bad) :
    ∑ q, ∑ t, w t * s q (corners (x t)) ≤
         (Fintype.card Q : ℝ) * bad.card := by
  classical
  rw [sum_comm, mul_comm]
  calc
    _ ≤ ∑ t, if t ∈ bad then (Fintype.card Q : ℝ) else 0 := by
      apply sum_le_sum
      intro t _
      by_cases h : t ∈ bad
      · rw [if_pos h]
        simpa using (sum_le_sum (s := univ) (fun q _ => bounded q t))
      · have nz : corners (x t) ≠ 0 := fun z => h (cover _ ((criterion two _).mp z))
        rw [if_neg h, ← mul_sum, cancel _ nz, mul_zero]
    _ = _ := by simp [← sum_filter]

end ReservedProduct

#print axioms ReservedProduct.criterion
#print axioms ReservedProduct.signed_bound
