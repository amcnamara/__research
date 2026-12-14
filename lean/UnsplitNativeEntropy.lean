import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite controls for the two-copy, one-label-per-star preparation. -/
namespace UnsplitNativeEntropy

/-- The smaller count after disabling k of the fifteen trials on the first bank.
    All entries have denominator 4^30. -/
def num (k : Nat) : Nat :=
  ((List.range (16-k)).map fun i =>
    ((List.range 16).map fun j =>
      Nat.choose (15-k) i * Nat.choose 15 j * 3^(30-k-i-j) *
      4^k * min i j).sum).sum

def scale : Nat := 10^20

/-- A lower approximation to the Bernstein coefficient for
    sum_{i=1}^{15} x^i/(2i(2i-1)) scaled by 10^20. -/
def price (k : Nat) : Nat :=
  ((List.range k).map fun j =>
    Nat.choose k (j+1) * (scale / (Nat.choose 15 (j+1) * (2*j+2) * (2*j+1)))).sum

set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

theorem all_prices :
    (List.range 16).all (fun k => decide (
      200 * scale * num 0 ≤ 200 * scale * num k + 871 * 4^30 * price k)) = true := by
  decide +kernel

theorem fair_margin :
    num 0 * 10^9 > 2817120266 * 4^30 := by
  decide +kernel

/-- Completing the square after charging the probability of the clone type counts. -/
theorem combined (d excess : ℝ)
    (h : 262026 / 100000000 - (871/100)*d ≤ excess) :
    (3:ℝ) / 10000 < d + (59522 / 15)*excess^2 := by
  linarith only [h, sq_nonneg (excess - 1500 / (2*59522*871))]

#print axioms all_prices
#print axioms fair_margin
#print axioms combined
end UnsplitNativeEntropy
