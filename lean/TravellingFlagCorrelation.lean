import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TravellingFlagCorrelation
open Finset

/-- Aggregate mixed-resource coefficients before converting the error. -/
theorem covariance {ι : Type} [Fintype ι]
    (x y z : ι → ℝ) {p q μ : ℝ} (hm : 0 ≤ μ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ex : ∑ i, x i ≤ 1-p) (ey : ∑ i, y i ≤ 1-q)
    (each : ∀ i, |z i| ≤ μ*(Real.sqrt (x i)*Real.sqrt (y i))) :
    |∑ i, z i| ≤ μ*(Real.sqrt (1-p)*Real.sqrt (1-q)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  exact (Real.sum_sqrt_mul_sqrt_le univ hx hy).trans (mul_le_mul
    (Real.sqrt_le_sqrt ex) (Real.sqrt_le_sqrt ey)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem transfer {p q a b μ : ℝ} (hm : 0 ≤ μ)
    (p₀ : 0 ≤ p) (p₁ : p ≤ 1) (q₀ : 0 ≤ q) (q₁ : q ≤ 1)
    (mean : a ≤ Real.sqrt p * Real.sqrt q)
    (centered : |b-a| ≤ μ*(Real.sqrt (1-p)*Real.sqrt (1-q))) :
    (1-μ)*(1-a) ≤ 1-b := by
  have d : Real.sqrt (1-p)*Real.sqrt (1-q) ≤ 1-a := by
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q),
      Real.sq_sqrt p₀, Real.sq_sqrt q₀,
      sq_nonneg (Real.sqrt (1-p) - Real.sqrt (1-q)),
      Real.sq_sqrt (sub_nonneg.mpr p₁), Real.sq_sqrt (sub_nonneg.mpr q₁)]
  linarith [mul_le_mul_of_nonneg_left d hm, le_abs_self (b-a)]

theorem triangleGap {d s : ℝ} (hd : 1 ≤ d)
    (budget : 4/25 ≤ s^2 + 4600*d*s) :
    1 ≤ (57500*d)^2*s^2 := by
  by_cases hs : 1 ≤ 57500*d*s
  · rw [← mul_pow]
    nlinarith
  · have a : 2/25 ≤ s^2 := by linarith
    have b : 25 ≤ (57500*d)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

end TravellingFlagCorrelation
#print axioms TravellingFlagCorrelation.covariance
#print axioms TravellingFlagCorrelation.transfer
#print axioms TravellingFlagCorrelation.triangleGap
