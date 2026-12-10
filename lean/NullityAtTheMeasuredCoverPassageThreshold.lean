import Std

namespace NullityAtTheMeasuredCoverPassageThreshold

/-- In a three-regular incidence system, j counts element rows hit three times. -/
theorem regular_cover_weight (w q j : Nat) (incidences : 3 * w = 3 * q + 2 * j) :
    q ≤ w ∧ w % 2 = q % 2 ∧ (w = q ↔ j = 0) := by
  omega

/-- All quantities except the finite correction n are scaled by the same positive
repetition count. The failure premise is the integer native cutoff, including equality. -/
theorem bank_nullity_on_failure (n nR tR bR fR wR dR rankR : Int)
    (dimension : dR = nR - fR) (rank : rankR = 4 * nR + 2 * tR + fR)
    (misses : 315 * nR + 270 * n ≤ 224 * nR + 112 * tR - 16 * bR + 64 * wR) :
    8 * dR + 16 * bR + 270 * n + 64 * (fR - wR) ≤ 56 * rankR - 307 * nR := by
  omega

/-- Pricing the extra distinguished site increases the ambient residual rank by n. -/
theorem site_nullity_on_failure (n nR tR bR fR wR dR rankR : Int)
    (dimension : dR = nR - fR) (rank : rankR = 5 * nR + 2 * tR + fR)
    (misses : 315 * nR + 270 * n ≤ 224 * nR + 112 * tR - 16 * bR + 64 * wR) :
    8 * dR + 16 * bR + 270 * n + 64 * (fR - wR) ≤ 56 * rankR - 363 * nR := by
  omega

/-- An extensive two-edge cut has t=76m+6l, with exactly five seam offsets. -/
theorem no_cheaper_two_seam_rank (a l : Int) (left : -2 ≤ l) (right : l ≤ 2)
    (above : 164 < 76 * a + 672 * l) (below : 76 * a + 672 * l ≤ 172) : False := by
  have cases : l = -2 ∨ l = -1 ∨ l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases cases with h | h | h | h | h <;> omega

#print axioms no_cheaper_two_seam_rank
#print axioms regular_cover_weight
#print axioms bank_nullity_on_failure
#print axioms site_nullity_on_failure
end NullityAtTheMeasuredCoverPassageThreshold
