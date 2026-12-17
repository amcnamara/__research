import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! On a single monomial, moving one degree from j to i and back
has coefficient a_j (a_i + 1). A degree-three cutoff at the
intermediate step removes precisely the terms with a_i = 2. -/

namespace LabelReturn

variable {I R : Type*} [CommRing R]

theorem odd {k : ℕ} (two : (2 : R) = 0)
    (s : Finset I) (a : I → R) (mass : ∑ j ∈ s, a j = 2 * (k : R) + 1) :
    ∑ j ∈ s, a j = 1 := by rw [mass, two, zero_mul, zero_add]

theorem raw [DecidableEq I]
    (two : (2 : R) = 0) (s : Finset I) (a : I → R) (mass : ∑ j ∈ s, a j = 1)
    (i : I) (hi : i ∈ s) (cases : a i = 0 ∨ a i = 1) :
    (∑ j ∈ s.erase i, a j * (a i + 1)) = a i + 1 := by
  have h := Finset.add_sum_erase s a hi
  rw [mass] at h
  rw [← Finset.sum_mul]
  rcases cases with hz|ho
  · rw [hz, zero_add] at h
    rw [h, one_mul]
  · rw [ho, one_add_one_eq_two, two, mul_zero]

theorem projected [DecidableEq I]
    (two : (2 : R) = 0) (s : Finset I) (a : I → R) (mass : ∑ j ∈ s, a j = 1)
    (i : I) (hi : i ∈ s) (d : ℕ) (bound : d ≤ 2) (hd : a i = (d : R)) :
    (∑ j ∈ s.erase i, if d = 2 then (0 : R) else a j * (a i + 1)) =
      if d = 0 then 1 else 0 := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with rfl | rfl | rfl
  · rw [Nat.cast_zero] at hd
    simp only [show (0:ℕ) ≠ 2 by decide, if_false, if_true]
    rw [raw two s a mass i hi (Or.inl hd), hd, zero_add]
  · rw [Nat.cast_one] at hd
    simp only [show (1:ℕ) ≠ 2 by decide, show (1:ℕ) ≠ 0 by decide, if_false]
    rw [raw two s a mass i hi (Or.inr hd), hd, one_add_one_eq_two, two]
  · simp

#print axioms odd
#print axioms raw
#print axioms projected
end LabelReturn
