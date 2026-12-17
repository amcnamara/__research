import Mathlib.Tactic

namespace AnOutsideVertexForAllCloseMasks
open Finset
variable {M W : Type}

/-- Distribute the errors at all the masks over the possible exterior
vertices. Fewer than one bundle per vertex suffices. -/
theorem root (near : Finset M) (outside : Finset W)
    (errors : M → W → ℕ) (d L : ℕ)
    (cost : ∀ i ∈ near, ∑ w ∈ outside, errors i w ≤ 2*d)
    (room : near.card * (2*d) < outside.card * L) :
    ∃ w ∈ outside, ∑ i ∈ near, errors i w < L := by
  by_contra! h
  have a := sum_le_sum h
  rw [sum_const, smul_eq_mul, sum_comm] at a
  have b := sum_le_sum cost
  rw [sum_const, smul_eq_mul] at b
  exact (Nat.not_le_of_gt room) (a.trans b)

/-- A nonempty cut in the graph remaining after the inspected vertices
are erased meets at least the order minus one bundles. -/
theorem outsideCut (a b m L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (room : m + 1 ≤ a+b) :
    m * L ≤ a * b * L := by
  have h : m ≤ a * b := by nlinarith
  exact Nat.mul_le_mul_right L h

#print axioms root
#print axioms outsideCut
end AnOutsideVertexForAllCloseMasks
