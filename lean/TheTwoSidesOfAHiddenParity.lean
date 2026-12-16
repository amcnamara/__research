import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Basic

namespace HiddenSides

open Finset

/-- The selected frequency times any basis function has zero correlation
with the whole list. On the support of the response only one sign remains.
Extract each coefficient separately. The nonzero weights are essential. -/
theorem noSingleSide {K I V : Type*} [Field K] [Fintype V] [DecidableEq I]
    (S : Finset I) (φ : I → V → K) (w c : I → K) (σ f : V → K)
    (pos : ∀ i ∈ S, w i ≠ 0)
    (orth : ∀ i ∈ S, ∀ j ∈ S,
      ∑ x, φ i x * φ j x = if j = i then w i else 0)
    (hidden : ∀ i ∈ S, ∀ j ∈ S, ∑ x, σ x * (φ i x * φ j x) = 0)
    (expansion : ∀ x, f x = ∑ j ∈ S, c j * φ j x)
    (side : ∀ x, f x ≠ 0 → σ x = 1) : ∀ x, f x = 0 := by
  have coeff (i : I) (hi : i ∈ S) : c i = 0 := by
    have kill : ∑ x, φ i x * f x = 0 := by
      calc
        _ = ∑ x, σ x * (φ i x * f x) := by
          refine sum_congr rfl fun x _ => ?_
          by_cases h : f x = 0
          · simp [h]
          · simp [side x h]
        _ = ∑ x, ∑ j ∈ S, c j * (σ x * (φ i x * φ j x)) := by
          simp_rw [expansion, mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ac_rfl
        _ = 0 := by
          rw [sum_comm]
          exact sum_eq_zero fun j hj => by rw [← mul_sum, hidden i hi j hj, mul_zero]
    have get : ∑ x, φ i x * f x = c i * w i := by
      calc
        _ = ∑ x, ∑ j ∈ S, c j * (φ i x * φ j x) := by
          simp_rw [expansion, mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ac_rfl
        _ = ∑ j ∈ S, c j * (if j = i then w i else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun j hj => by rw [← mul_sum, orth i hi j hj]
        _ = _ := by simp [mul_ite, hi]
    exact (mul_eq_zero.mp (get.symm.trans kill)).resolve_right (pos i hi)
  intro x
  rw [expansion]
  exact sum_eq_zero fun j hj => by rw [coeff j hj, zero_mul]

/-- For binary-affine coordinates use the other block. Values of a
multilinear polynomial on a down-ball determine every coefficient. -/
theorem smallWords {I K : Type*} [DecidableEq I] [AddCommMonoid K]
    (d : ℕ) (c : Finset I → K)
    (deg : ∀ s, d < s.card → c s = 0)
    (van : ∀ t : Finset I, t.card ≤ d → ∑ s ∈ t.powerset, c s = 0) :
    ∀ t, c t = 0 := by
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : t.card ≤ d
    · have ht : t ∈ t.powerset := mem_powerset.mpr (Subset.refl t)
      have hz := van t h
      rw [sum_eq_single_of_mem t ht] at hz
      · exact hz
      · intro s hs ne
        exact ih s (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, ne⟩)
    · exact deg t (Nat.lt_of_not_le h)

end HiddenSides

#print axioms HiddenSides.noSingleSide
#print axioms HiddenSides.smallWords
