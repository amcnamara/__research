import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace PostselectedBinaryRequests

/-- A fraction D of matrices have their good mass outside a relative
    radius rho around a benchmark p.  First and second moments may have
    relative error e.  The tail bound itself is supplied before division. -/
theorem relative (D rho p e first second : ℝ) (hp : 0 < p)
    (low : (1-e)*p ≤ first)
    (high : second ≤ (1+e)*p^2)
    (tail : D * (rho*p)^2 ≤ second - 2*p*first + p^2) :
    D * rho^2 ≤ 3*e := by
  apply le_of_mul_le_mul_right _ (show 0 < p^2 from pow_pos hp 2)
  linarith [mul_le_mul_of_nonneg_left low hp.le]

/-- Conditional on being flagged, the singleton share is bounded below
    even when the unconditional rate becomes exponentially small. -/
theorem conditional (screen singleton p c : ℝ)
    (hc : 0 ≤ c) (upper : screen ≤ (3/2)*p)
    (lower : c*p/2 ≤ singleton) :
    c * screen / 3 ≤ singleton := by
  linarith [mul_le_mul_of_nonneg_left upper hc]

/-- A rank change of at most twice the edit budget cannot evade the gate. -/
theorem suppressed (B first last edits threshold : ℕ)
    (start : first + threshold + 2*edits ≤ B)
    (change : last ≤ first + 2*edits) :
    last + threshold ≤ B := by
  linarith

#print axioms relative
#print axioms conditional
#print axioms suppressed
end PostselectedBinaryRequests
