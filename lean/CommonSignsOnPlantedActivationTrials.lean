import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CommonSignsOnPlantedActivationTrials

open Finset

/-- Three outward layers around a putative small cut in the cubic graph. -/
theorem layers :
    (283 : ℝ) ^ 2 > 8 * 100^2 ∧
    (283 : ℝ) * 525 ≤ 100 * (1000 + 2 * 246) ∧
    (283 : ℝ) * 246 ≤ 100 * (525 + 2 * 86) ∧
    (283 : ℝ) * 86 ≤ 100 * 246 := by
  norm_num

/-- The sum of f is at most 38 and its squared norm is left symbolic.
    The two-edge cut gives two boundary incidences, each losing 475/1000
    against the value one on the entire shore. -/
theorem center (population side total squared form : ℝ)
    (size : 4096 ≤ population) (small : 6 ≤ side)
    (lower : 0 ≤ total) (upper : total ≤ 38)
    (layersBound : (283 / 100) * squared + (17 / 100) * side - 95/100 ≤ form)
    (spectral : population * form - 3 * total ^ 2 ≤
        (283 / 100) * (population * squared - total ^ 2)) :
    False := by
  have a : (283 / 100) * squared + 7 / 100 ≤ form := by linarith
  have b : total ^ 2 ≤ 38^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 38 + total by linarith)]
  have p : 0 ≤ population := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left a p, spectral, size, b]

/-- Charge a failed sign to one leaf. Correlations between the failures of
    different leaves and the use of distinct exposure trees do not matter. -/
theorem simultaneous {I S : Type} (leaves : Finset I) (signs : Finset S)
    (penalty : I → S → ℝ) (budget : ℝ)
    (nonneg : ∀ i ∈ leaves, ∀ s ∈ signs, 0 ≤ penalty i s)
    (individual : ∀ i ∈ leaves, ∑ s ∈ signs, penalty i s ≤ budget)
    (joint : leaves.card * budget < (signs.card : ℝ)) :
    ∃ s ∈ signs, ∀ i ∈ leaves, penalty i s < 1 := by
  classical
  by_contra allMiss
  have bad (s : S) (hs : s ∈ signs) : 1 ≤ ∑ i ∈ leaves, penalty i s := by
    have neg : ¬ ∀ i ∈ leaves, penalty i s < 1 := fun h => allMiss ⟨s, hs, h⟩
    obtain ⟨i, hbad⟩ := not_forall.mp neg
    obtain ⟨hi,h⟩ := not_forall.mp hbad
    exact (not_lt.mp h).trans
      (single_le_sum (fun j hj => nonneg j hj s hs) hi)
  have comparison := sum_le_sum bad
  rw [sum_comm (s := signs) (t := leaves)] at comparison
  have upper := sum_le_sum individual
  have bound := comparison.trans upper
  exact (not_lt.mpr (show (signs.card : ℝ) ≤ leaves.card * budget from
    by simpa using bound)) joint

#print axioms layers
#print axioms center
#print axioms simultaneous

end CommonSignsOnPlantedActivationTrials
