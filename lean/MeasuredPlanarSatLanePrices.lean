import Std

namespace MeasuredPlanarSatLanePrices

/-- Twice the incidence charge, in units with one free/free half endpoint.
The sign-changing lane is false in exactly one of the two kinds of star. -/
theorem complementary_incidence (t a b : Nat) (opposite : a + b = 1) :
    2 * (3 * ((t + a) / 2) + 4 * ((t + b) / 2)) ≤ 7 * t + t % 2 := by
  omega

/-- Two integer bank counts with odd parity each incur a positive minimum. -/
theorem odd_banks (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    1 ≤ min a b := by omega

/-- Twice the thick-set internal edge count plus cut equals cubic incidence. -/
theorem thick_cut (n t e cut : Int) (incidence : 2 * e + cut = 3 * t) :
    4 * (7 * n + 2 * t + e) = 7 * (4 * n + 2 * t) - 2 * cut := by omega

theorem thick_odd_cut (n t e cut : Int) (incidence : 2 * e + cut = 3 * t) :
    4 * (9 * n + 2 * t + e) = 7 * (5 * n + 2 * t) + n - 2 * cut := by omega

#print axioms complementary_incidence
#print axioms odd_banks
#print axioms thick_cut
#print axioms thick_odd_cut
end MeasuredPlanarSatLanePrices
