import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace OneAlternativeLawPerPrefixLength

/-- A later block supplies the old controls used to choose the earlier row. -/
theorem reverse_extension {I J : Type} [Fintype I] [Fintype J]
    (later : I → ℝ) (earlier : I → J → ℝ)
    (hl : ∑ i, later i = 1) (he : ∀ i, ∑ j, earlier i j = 1) :
    ∑ i, ∑ j, later i * earlier i j = 1 := by
  simp_rw [← Finset.mul_sum, he, mul_one]
  exact hl

/-- At a cut the alternative law and threshold may differ from all other cuts. -/
theorem survival (ρ D truth cover estimate : ℝ)
    (heavy : ρ ≤ truth) (price : truth ≤ D * cover)
    (accurate : |D * estimate - D * cover| ≤ ρ/4) :
    3 * ρ/4 ≤ D * estimate := by
  linarith [(abs_le.mp accurate).1]

theorem retained (ρ D cover estimate : ℝ)
    (pass : 3 * ρ/4 ≤ D * estimate)
    (accurate : |D * estimate - D * cover| ≤ ρ/4) :
    ρ ≤ 2 * D * cover := by
  linarith [(abs_le.mp accurate).2]

theorem level_cap {X : Type} [Fintype X]
    (kept : Finset X) (cover : X → ℝ) (D ρ : ℝ) (hD : 0 < D)
    (mass : ∑ x, cover x = 1) (pos : ∀ x, 0 ≤ cover x)
    (large : ∀ x ∈ kept, ρ ≤ 2 * D * cover x) :
    kept.card * ρ ≤ 2 * D := by
  have upper : ∑ x ∈ kept, cover x ≤ 1 := by
    rw [← mass]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => pos x)
  calc
    (kept.card : ℝ) * ρ = ∑ _x ∈ kept, ρ := by simp
    _ ≤ ∑ x ∈ kept, 2 * D * cover x := Finset.sum_le_sum large
    _ = 2 * D * ∑ x ∈ kept, cover x := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * D := by
      simpa using mul_le_mul_of_nonneg_left upper
        (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hD.le)

#print axioms reverse_extension
#print axioms survival
#print axioms retained
#print axioms level_cap
end OneAlternativeLawPerPrefixLength
