import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The vectors can include arbitrary workspace and many simultaneous solutions.
Use the real structure of the complex Hilbert space. The geometric statement
only needs one superposition and its four images. The circuit comparison is
with the entire normalized input, allowing an orthogonal failed-answer flag.
-/
namespace SimultaneousNeighborReadout
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The disagreement of the two neighbor images costs quadratically.
The error in the tilted center expansion costs once. -/
theorem neighbors (c g v w : E) (t a b : ℝ)
    (ht : 0 ≤ t) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (horth : ⟪g, w⟫ = 0)
    (ha : ‖v - w‖ ≤ a) (hb : ‖g - c - t • v‖ ≤ b) :
    t * (1 - a^2 / 2) - b ≤ -⟪c, w⟫ := by
  have h : 1 - a^2 / 2 ≤ ⟪v, w⟫ := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [norm_sub_sq_real, hv, hw] at hsq
    linarith
  have hbt : -b ≤ ⟪g - c - t • v, w⟫ := by
    have h0 := abs_real_inner_le_norm (g - c - t • v) w
    rw [hw, mul_one] at h0
    exact (abs_le.mp (h0.trans hb)).1
  rw [inner_sub_left, inner_sub_left, horth, real_inner_smul_left] at hbt
  linarith [mul_le_mul_of_nonneg_left h ht]

/-- A candidate of mass r², an orthogonal failure history f, and arbitrary
coherent implementation error at most e. The lower bound uses overlap with
one unit vector c in the accepted raw output space. -/
theorem success (c w f actual : E) (r rate e raw : ℝ)
    (hc : ‖c‖ = 1) (hf : ⟪c, f⟫ = 0) (hr : 0 ≤ r) (ha : 0 ≤ rate)
    (geo : rate ≤ -⟪c, w⟫) (err : ‖actual - (r • w + f)‖ ≤ e)
    (accept : ⟪c, actual⟫ ^ 2 ≤ raw) :
    r^2 * rate^2 - 2 * (r * rate) * e ≤ raw := by
  have he : ⟪c, actual - (r • w + f)⟫ ≤ e := by
    have h := abs_real_inner_le_norm c (actual - (r • w + f))
    rw [hc, one_mul] at h
    exact (le_abs_self _).trans (h.trans err)
  rw [inner_sub_right, inner_add_right, hf, real_inner_smul_right] at he
  have h1 : r * rate + ⟪c, actual⟫ ≤ e := by
    linarith [mul_le_mul_of_nonneg_left geo hr]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr ha)
  nlinarith [sq_nonneg (r * rate + ⟪c, actual⟫)]

end SimultaneousNeighborReadout

#print axioms SimultaneousNeighborReadout.neighbors
#print axioms SimultaneousNeighborReadout.success
