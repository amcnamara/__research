import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PlantedListTransfer

/-- The hypothesis on variance is obtained by averaging low-rank changes.
A low value of g can allow complete failure. Higher values are protected by
repeated guesses. We do not assume that rerunning on one file amplifies g. -/
theorem miss {ι : Type} (I : Finset ι) (p g fail : ι → ℝ) (m v e : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (total : ∑ i ∈ I, p i = 1)
    (hm : 0 < m) (he : 0 ≤ e)
    (variance : ∑ i ∈ I, p i * (g i-m)^2 ≤ v*m)
    (always : ∀ i ∈ I, fail i ≤ 1)
    (repeatGood : ∀ i ∈ I, m/2 ≤ g i → fail i ≤ e) :
    m * (∑ i ∈ I, p i * fail i) ≤ 4*v + m*e := by
  have hpoint : ∀ i ∈ I, m^2 * (p i * fail i) ≤
      4 * (p i * (g i-m)^2) + m^2*e*p i := by
    intro i hi
    have h : m^2 * fail i ≤ 4 * (g i-m)^2 + m^2*e := by
      rcases le_total (m/2) (g i) with ha|ha
      · nlinarith only [mul_le_mul_of_nonneg_left (repeatGood i hi ha) (sq_nonneg m),
          sq_nonneg (g i-m)]
      · nlinarith only [mul_le_mul_of_nonneg_left (always i hi) (sq_nonneg m),
          mul_nonneg (sq_nonneg m) he, sq_nonneg (m/2-g i),
          mul_nonneg hm.le (sub_nonneg.mpr ha)]
    nlinarith only [mul_le_mul_of_nonneg_left h (hp i hi)]
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, total] at h
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [h,variance]

/-- On ordinary buckets expected number missed is at most L F.
Using occupancy x to tilt the ordinary law bounds the failure probability
for the full list on planted inputs, not just loss of the planted word. -/
theorem lists {ι : Type} (I : Finset ι) (p x bad : ι → ℝ) (L F : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hL : 0 < L)
    (hb : ∀ i ∈ I, bad i ^ 2 ≤ bad i)
    (ordinary : ∑ i ∈ I, p i * bad i ≤ L * F)
    (moment : ∑ i ∈ I, p i * x i ^ 2 ≤ L + L ^ 2) :
    (∑ i ∈ I, p i * x i * bad i) ^ 2 ≤ L ^ 2 * ((1+L)*F) := by
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul I
    (r := fun i => p i * x i * bad i) (f := fun i => p i * x i ^ 2)
    (g := fun i => p i * bad i ^ 2)
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i _ => by ring)
  have d := (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi)
    (hp i hi)).trans ordinary
  have w := mul_le_mul moment d
    (Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (add_nonneg hL.le (sq_nonneg _))
  nlinarith only [cs,w]

#print axioms miss
#print axioms lists
end PlantedListTransfer
