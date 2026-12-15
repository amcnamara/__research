import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PaddedTripleWidth

/-- Each completed request has k free alternatives per surviving
core word. The blind added rows hit a designated core with probability
p/k. This is the contribution of exactly one of those k extensions. -/
theorem cancel {ι : Type} (I : Finset ι) (p core exact : ι → ℝ)
    (k : ι → ℝ) (pos : ∀ i ∈ I, 0 < k i)
    (ambiguity : ∀ i ∈ I, core i = k i * exact i) :
    (∑ i ∈ I, p i / k i * core i) = ∑ i ∈ I, p i * exact i := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [ambiguity i hi, ← mul_assoc, div_mul_cancel₀ _ (pos i hi).ne']

/-- Exact density reweighting also gives the transfer in aggregate.
The two files have equal expected occupancy L, including all rank failures. -/
theorem transfer (L ordinary paddedOrd plant paddedPlant : ℝ)
    (pos : 0 < L) (same : ordinary = paddedOrd)
    (core : ordinary = L * plant) (padded : paddedOrd = L * paddedPlant) :
    plant = paddedPlant := by
  apply mul_left_cancel₀ pos.ne'
  exact core.symm.trans (same.trans padded)

/-- A finite set of widths weighted by q, where the weight cap is five
and the forced normalization is at least 3 / 32. -/
theorem cheap {ι : Type} (I : Finset ι) (w a : ι → ℝ) (p δ : ℝ)
    (den : 3/32 ≤ p) (hd : 0 ≤ δ) (hw : ∀ i ∈ I, w i ≤ 5)
    (ha : ∀ i ∈ I, 0 ≤ a i)
    (paid : p * δ ≤ ∑ i ∈ I, w i * a i) :
    3 * δ ≤ 160 * ∑ i ∈ I, a i := by
  have h := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (ha i hi)
  rw [← Finset.mul_sum] at h
  nlinarith only [paid,h,mul_le_mul_of_nonneg_right den hd]

#print axioms cancel
#print axioms transfer
#print axioms cheap
end PaddedTripleWidth
