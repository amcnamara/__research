import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Natural logs. The finite spectral law under the true input may have zero atoms.
The exponential majorant on the comparison law is supplied separately. -/
namespace SpectralAdviceTilt
open Finset Real
variable {ι : Type*} [Fintype ι]

theorem entropyTilt (p q z : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (total : ∑ i, p i = 1) (budget : ∑ i, q i * exp (z i) ≤ 1) :
    ∑ i, p i * z i ≤ ∑ i, p i * log (p i / q i) := by
  have point (i : ι) :
      p i * z i ≤ p i * log (p i / q i) + q i * exp (z i) - p i := by
    rcases (hp i).eq_or_lt with ha|ha
    · simpa [← ha] using (mul_pos (hq i) (exp_pos (z i))).le
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (mul_pos (hq i) (exp_pos (z i))) ha)) ha.le
    rw [log_div (mul_pos (hq i) (exp_pos (z i))).ne' ha.ne',
        log_mul (hq i).ne' (exp_pos _).ne', log_exp,
        mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h
    rw [log_div ha.ne' (hq i).ne']
    linarith
  apply (sum_le_sum fun i (_ : i ∈ univ) => point i).trans
  rw [sum_sub_distrib, sum_add_distrib, total]
  linarith

theorem twoPoint (p q x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (total : ∑ i, p i = 1) {a r b t : ℝ} (hr : 0 < r) (hrb : r < b)
    (hb : b < 1) (ht : 0 ≤ t)
    (slope : t * (1 - a) = log (b / r) - log ((1-b)/(1-r)))
    (av : (1-b)*a + b ≤ ∑ i, p i * x i)
    (mom : ∑ i, q i * exp (t*x i) ≤ (1-r)*exp (t*a) + r*exp t) :
    b * log (b / r) + (1-b)*log ((1-b)/(1-r)) ≤
      ∑ i, p i * log (p i / q i) := by
  have h0 : 0 < b := hr.trans hrb
  have h1 : 0 < 1-r := sub_pos.mpr (hrb.trans hb)
  let c := log (b/r) - t
  have step : c + t*a = log ((1-b)/(1-r)) := by dsimp [c]; linarith
  have bill : ∑ i, q i * exp (c+t*x i) ≤ 1 := by
    calc
      _ = exp c * ∑ i, q i * exp (t*x i) := by
        simp_rw [exp_add, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ exp c * ((1-r)*exp (t*a) + r*exp t) :=
        mul_le_mul_of_nonneg_left mom (exp_pos _).le
      _ = (1-r)*exp (c+t*a) + r*exp (c+t) := by rw [exp_add, exp_add]; ring
      _ = 1 := by
        rw [step, exp_log (div_pos (sub_pos.mpr hb) h1), show c+t = log (b/r) by
          dsimp [c]; ring, exp_log (div_pos h0 hr),
          mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ hr.ne']
        ring
  apply le_trans _ (entropyTilt p q (fun i => c+t*x i) hp hq total bill)
  calc
    _ = c + t*((1-b)*a + b) := by rw [← step, show log (b/r) = c+t by dsimp [c]; ring]; ring
    _ ≤ c + t*(∑ i, p i * x i) := by gcongr
    _ = ∑ i, p i * (c+t*x i) := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, total, one_mul, mul_sum]
      exact congrArg (c+·) (sum_congr rfl fun _ _ => by ring)

end SpectralAdviceTilt
#print axioms SpectralAdviceTilt.entropyTilt
#print axioms SpectralAdviceTilt.twoPoint
