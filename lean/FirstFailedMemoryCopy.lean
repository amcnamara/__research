import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FirstFailedMemoryCopy
open Finset

theorem cost {ι : Type} [Fintype ι] (u : ι → ℝ) {A B e d r : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hr : 1 ≤ r)
    (scale : (∑ i, u i) = r * Real.sqrt (∑ i, (u i)^2))
    (cap : d ≤ 4) (full : d ≤ (∑ i, u i)+e^2)
    (test : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
     ∑ i, w i * u i ≤ A * Real.sqrt (∑ i, (w i)^2) * e + B * (∑ i, w i) * e^2) :
    d ≤ (4+A+B)*r*e := by
  have r₀ : 0 ≤ r := by linarith
  set q := Real.sqrt (∑ i, (u i)^2) with hq
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have norm : q^2 = ∑ i, (u i)^2 := Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg _))
  have w := test u hu
  rw [← hq, scale, show (∑ i, u i*u i) = q^2 by simpa only [sq] using norm.symm] at w
  have point : q ≤ A * e + B * r * e^2 := by
    rcases hq₀.eq_or_lt with h|h
    · rw [← h]
      positivity
    exact le_of_mul_le_mul_left (by nlinarith) h
  have le : e ≤ r*e := by nlinarith
  have pos : 0 ≤ r*e := by positivity
  by_cases small : r*e ≤ 1
  · have sq : (r*e)^2 ≤ r*e := by nlinarith
    have e2 : e^2 ≤ r*e := by nlinarith
    rw [scale] at full
    nlinarith [mul_le_mul_of_nonneg_left point r₀,mul_le_mul_of_nonneg_left sq hB]
  · nlinarith [mul_nonneg hA pos,mul_nonneg hB pos]

end FirstFailedMemoryCopy
#print axioms FirstFailedMemoryCopy.cost
