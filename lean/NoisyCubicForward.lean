import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Ledger algebra after the two information-flow inequalities.
No inverse protocol or per-wire reversal assumption. -/
namespace NoisyCubicForward

theorem compare {C a b x y p q loss : ℝ} (ha : x - a ≤ p)
    (hb : b - y ≤ q) (hmid : y - x ≤ loss) (hcost : p + q = 2*C) :
    b - a ≤ 2*C + loss := by
  linarith

theorem bothOrbits {q a u v e c : ℝ} (hq : 0 < q) (hq' : 2*q ≤ 1)
    (ha : 0 ≤ a) (hu : 0 ≤ u)
    (charged : a * ((1-q)*u + q*v) ≤ e) (small : e ≤ c*q) :
    a * (u+v) ≤ c := by
  have h := mul_nonneg (mul_nonneg ha hu) (sub_nonneg.mpr hq')
  apply le_of_mul_le_mul_right _ hq
  nlinarith

-- A fixed fraction of q beats the silent response uniformly, including q=1/2.
theorem contrast {q e c : ℝ} (hq : 0 ≤ q) (hq' : 2*q ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (small : e ≤ c*q) :
    e*(1-e) ≤ c*(2-c)*(q*(1-q)) := by
  have t : c*q ≤ q := mul_le_of_le_one_left hq hc'
  have h : 0 ≤ 1-c*q-e := by linarith
  have s := mul_nonneg (sub_nonneg.mpr small) h
  have b := mul_nonneg (mul_nonneg (mul_nonneg hc hq)
    (sub_nonneg.mpr hc')) (sub_nonneg.mpr hq')
  linear_combination s + b

-- Sum arithmetical rates, absorbing a copied sign charge by the other price.
theorem combined {C u v fee : ℝ} (positive : 0 ≤ u)
    (smooth : u ≤ C) (cap : v - fee ≤ C) (absorb : fee ≤ u) :
    max u v ≤ 2*C := by
  exact max_le (by linarith) (by linarith)

end NoisyCubicForward
#print axioms NoisyCubicForward.compare
#print axioms NoisyCubicForward.bothOrbits
#print axioms NoisyCubicForward.contrast
#print axioms NoisyCubicForward.combined
