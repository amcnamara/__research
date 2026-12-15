import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SparseParityAccess

/-- Three hidden bits, paid masks spanning one dimension.
Here u is sqrt(3) times the cosine. -/
theorem small (u : ℝ) (hu : 0 ≤ u) :
    8 * (1 + 2*u)^2 * (3-u^2) < 147 := by
  have eq : 147 - 8 * (1 + 2*u)^2 * (3-u^2) =
      (u-11/10)^2 * (32*u^2 + 512/5*u + 1214/25) +
        50 * (u-11/10-96/3125)^2 + 123443/390625 := by ring
  have hl : 0 ≤ (32*u^2 + 512/5*u + 1214/25) := by nlinarith
  linarith [mul_nonneg (sq_nonneg (u-11/10)) hl, sq_nonneg (u-11/10-96/3125)]

/-- Three hidden bits, two independent paid masks. -/
theorem two (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (circle : a^2+c^2=1) :
    (3/2 + 2*c)*a ≤ 97/40 := by
  by_cases h : a ≤ 19/20
  · nlinarith [sq_nonneg (a-c)]
  · have h' : c ≤ 1/3 := by nlinarith
    have h'' : a ≤ 1 := by nlinarith [sq_nonneg c]
    nlinarith

/-- n is the exceptional affine subspace size. Its square-root
parameter u is at most v, the corresponding parameter at n = s/2. -/
theorem compare (u v s : ℝ) (hv : u ≤ v) (hs : s=2*(v^2+1)) :
    2*(s-(u^2+1))+s*u ≤ s*(1+v) := by
  have h : 0 ≤ (v-u)*(s-2*(u+v)) :=
    mul_nonneg (sub_nonneg.mpr hv) (by nlinarith [sq_nonneg (v-1)])
  linarith

/-- The comparison beats the free flat response 1/t at t = sqrt(s). -/
theorem large (t v : ℝ) (ht : 4 ≤ t) (hv : 0 ≤ v) (hs : t^2=2*(v^2+1)) :
    t*(1+v) < t^2-1 := by
  have h : v < t-5/4 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t-1 by linarith)]
  nlinarith

#print axioms small
#print axioms two
#print axioms compare
#print axioms large
end SparseParityAccess
