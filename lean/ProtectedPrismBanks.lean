import Mathlib.Tactic

/- The parameters are integers to retain the subtracted terms of each budget.
   The hypotheses in the protected case are bounds on the actual children,
   not equalities assuming independence between switches. -/
namespace ProtectedPrismBanks

def price (e : ℤ) := e * (2*e-1)
def initial (k : ℤ) := 3 * (3*k+2) * (2*k+10)

/-- Count the settings once per compatible choice, including equal residuals. -/
theorem joined (k : ℤ) (hk : 2 ≤ k) :
    (2*k^2+3*k) * (3*k+2) * price 27 < price (initial k) := by
  let z := k-2
  have hz : 0 ≤ z := by unfold z; omega
  have h : 0 < (3*k+2) * (216*z^3 + 738*z^2 + 2901*z + 8148) := by
    have : 0 < k := by omega
    positivity
  apply sub_pos.mp
  convert h using 1
  unfold initial price z
  ring

theorem unitBound (k : ℤ) (hk : 2 ≤ k) :
    price (initial k) <
      price (3 * (3*k+2) * (2*k+9)) + price (3 * (3*k+2) * (k+8)) := by
  have hk' : 0 < k := by omega
  have h : 0 < 3*(3*k+2)*(18*k^3 + 228*k^2 + 953*k + 533) := by positivity
  apply sub_pos.mp
  convert h using 1
  unfold initial price
  ring

theorem afterPins {k t a b : ℤ} (hk : 64 ≤ k) (ht : 20*t ≤ k)
    (ha : 3 * (3*k-1-t) * (2*k+6-t) ≤ a)
    (hb : 3 * (3*k-1-t) * (k+8-t) ≤ b) :
    9 * initial k ≤ 10*a ∧ 9 * initial k ≤ 20*b := by
  have hs : 59*k-20 ≤ 20 * (3*k-1-t) := by omega
  have hu : 39*k+120 ≤ 20 * (2*k+6-t) := by omega
  have hv : 19*k+160 ≤ 20 * (k+8-t) := by omega
  have h1 := mul_le_mul hs hu (by omega) (by omega)
  have h2 := mul_le_mul hs hv (by omega) (by omega)
  unfold initial
  constructor
  · nlinarith [sq_nonneg (k-64)]
  · nlinarith [sq_nonneg (k-64)]

theorem refuses {k t parent a b : ℤ} (hk : 64 ≤ k) (ht : 20*t ≤ k)
    (hp : 0 ≤ parent) (he : parent ≤ initial k)
    (ha : 3 * (3*k-1-t) * (2*k+6-t) ≤ a)
    (hb : 3 * (3*k-1-t) * (k+8-t) ≤ b) :
    price parent < price a + price b := by
  have h : 15 ≤ initial k := by unfold initial; nlinarith
  have ⟨hu,hv⟩ := afterPins hk ht ha hb
  have h1 := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 10*a + 9*initial k - 5 by omega)
  have h2 := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 20*b + 9*initial k - 10 by omega)
  have h3 := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*initial k + 2*parent - 1 by omega)
  have h4 := mul_pos (show 0 < initial k by omega) (show 0 < initial k - 14 by omega)
  unfold price
  nlinarith

end ProtectedPrismBanks

#print axioms ProtectedPrismBanks.joined
#print axioms ProtectedPrismBanks.unitBound
#print axioms ProtectedPrismBanks.afterPins
#print axioms ProtectedPrismBanks.refuses
