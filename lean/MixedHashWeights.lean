import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MixedHashWeights

/-- A trit width with inverse survival probability a in [2d,6d)
    gives useful singleton weight at least d/2 in expectation. -/
theorem useful (a d u : ℝ) (hd : 0 < d) (lo : 2*d ≤ a)
    (moment : d*a - d^2 ≤ a*u) : d/2 ≤ u := by
  have : 0 < a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left lo hd.le]

/-- Tail sum of the last trit level with multiplicity at least two.
    Choose a power of three b in (d/4,3d/4]. -/
theorem tail (d b : ℝ) (hd : 0 < d) (lo : d/4 < b) (hi : b ≤ 3*d/4) :
    b + d^2/(6*b) ≤ d := by
  have hb : 0 < b := by linarith
  have pos : 0 < 6*b := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ pos]
  nlinarith [mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hi)]

/-- M,S,G,B are respectively the original count, truncated selected weight,
    last good weight and last tied weight. W must be positive. -/
theorem share (M S G B : ℝ) (hM : 0 < M) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (small : S ≤ 6*M) (good : S ≤ G) (live : 0 < G+B) :
    (5*S-B)/M ≤ 54*G/(G+B) := by
  rw [div_le_div_iff₀ hM live]
  have nonneg : 0 ≤ (G-S)*(54*M-5*S+B) :=
    mul_nonneg (sub_nonneg.mpr good) (by linarith)
  nlinarith [mul_nonneg hS (sub_nonneg.mpr small), sq_nonneg (2*S-B)]

theorem force (s b v p : ℝ) (first : 1/2 ≤ s) (last : b ≤ 1)
    (h : 5*s-b ≤ 54*v) (isolated : v/32 ≤ p) :
    1/1536 ≤ (3/4)*p := by
  linarith

#print axioms useful
#print axioms tail
#print axioms share
#print axioms force
end MixedHashWeights
