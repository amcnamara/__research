import Mathlib.Tactic

/- Only the aggregate absolute mass is bounded.  A single biased
   ancillary state need not give a unit sum in a fixed row. -/
namespace BandOfAntipodalResponses
open Finset

/-- A common non-antipodal coefficient gap pays for every selected
    response, including off-diagonal leakage. -/
theorem deficit (N g score r a b E : ℝ)
    (g₀ : 0 ≤ g) (g₁ : g ≤ 1) (mass : a + b ≤ N)
    (re : r ≤ a) (obj : score ≤ r + (1-g)*b) (err : E ≤ 2*(N-r)) :
    g*E ≤ 2*(N-score) := by
  have hb : b ≤ N-r := by linarith
  linarith only [obj, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr g₁),
    mul_le_mul_of_nonneg_left err g₀]

/-- Tangent to the square at 1/10, applied before averaging. -/
theorem band {ι : Type*} (s : Finset ι) (e : ι → ℝ) (N δ : ℝ)
    (h : ∑ i ∈ s, (e i)^2 ≤ N^3*δ)
    (hs : 512 * (s.card : ℝ) = N) (hd : N^2 * δ ≤ 1/65536) :
    ∑ i ∈ s, e i ≤ (s.card : ℝ)/10 := by
  have hN : 0 ≤ N := hs ▸ (by positivity : (0:ℝ) ≤ 512 * (s.card : ℝ))
  have ht : ∑ i ∈ s, e i ≤ ∑ i ∈ s, (5 * (e i)^2 + 1/20) := by
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (e i - 1/10)]
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  linarith only [ht, h, hs, hN, mul_le_mul_of_nonneg_left hd hN]

/-- Four approximate single-register modes, one band loss and a
    separate additive estimation error. -/
theorem signal (obs q a b c d e t : ℝ)
    (err : |obs-q| ≤ a+b+c+d+e+t)
    (ha : a ≤ 3/100) (hb : b ≤ 3/100) (hc : c ≤ 3/100)
    (hd : d ≤ 3/100) (he : e ≤ 1/10) (ht : t ≤ 1/8) :
    |obs-q| < 7/20 := by linarith

#print axioms deficit
#print axioms band
#print axioms signal
end BandOfAntipodalResponses
