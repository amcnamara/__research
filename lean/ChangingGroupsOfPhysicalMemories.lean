import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- The common defect includes both column losses and the empty support.
   The hit law pays the two masses on a touched nonempty support. -/
namespace ChangingGroupsOfMemories
open Finset

theorem cover {I J : Type} (D : Finset I) (S : Finset J) (w : I → ℝ)
    (a b : J → ℝ) (u : ℝ) (hit : I → J → Prop) [∀ i s, Decidable (hit i s)]
    (hw : ∀ i ∈ D, 0 ≤ w i) (ha : ∀ s ∈ S, 0 ≤ a s)
    (hb : ∀ s ∈ S, 0 ≤ b s) (hu : 0 ≤ u)
    (total : 1 ≤ ∑ i ∈ D, w i)
    (pay : ∀ s ∈ S, 1 ≤ ∑ i ∈ D, if hit i s then w i else 0) :
    u + ∑ s ∈ S, a s ≤
      ∑ i ∈ D, w i * (u + ∑ s ∈ S, if hit i s then a s else b s) := by
  simp only [mul_add, mul_sum, sum_add_distrib]
  rw [← sum_mul, sum_comm (s := D) (t := S)]
  apply add_le_add
  · exact le_mul_of_one_le_left hu total
  · apply sum_le_sum
    intro s hs
    refine (le_mul_of_one_le_left (ha s hs) (pay s hs)).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    by_cases h : hit i s
    · simp [h]
    · simpa [h] using mul_nonneg (hw i hi) (hb s hs)

#print axioms cover
end ChangingGroupsOfMemories
