import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Range

/-!
Order the old columns by coordinate and then by cell.
At fixed v only one cell can contribute to a prefix.
-/

namespace AddressPrefix

open Finset

theorem coordinate (b v q i j : ℕ) (hv : v < b) (hi : i < b) :
    j * b + v ≤ q * b + i ↔ j < q + (if v ≤ i then 1 else 0) := by
  have strict (u w t : ℕ) (h : u < w) (ht : t < b) : u*b+t < w*b := by
    have hu := Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at hu
    omega
  have h₁ := strict j q v
  have h₂ := strict q j i
  by_cases hj : j = q
  · subst j
    split <;> omega
  · split <;> omega

theorem cutAfter {G : Type*} [AddCommMonoid G]
    (b v q i r : ℕ) (hv : v < b) (hi : i < b) (f : ℕ → ℕ → G) :
    (∑ j ∈ range r, ∑ u ∈ range b,
      if u = v ∧ j*b+u ≤ q*b+i then f j u else 0) =
    ∑ j ∈ range r, if j < q + (if v ≤ i then 1 else 0) then f j v else 0 := by
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem v (mem_range.mpr hv)]
  · simp only [true_and, coordinate b v q i j hv hi]
  · intro w _ hw
    simp [hw]

theorem fresh {K A : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (f : K → A) (S : Finset K) (z : A) :
    (∑ a : A, if a + (∑ i ∈ S, f i) = z then 1 else 0 : ℕ) = 1 := by
  simp only [← eq_sub_iff_add_eq]
  simp

end AddressPrefix

#print axioms AddressPrefix.cutAfter
#print axioms AddressPrefix.fresh
