import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Basic

namespace StablePrefixProjection

/-- In the removed left space, split the true matrix at a right subspace.
    The three inputs are the error inside it, the residual spectral charge
    on its retained directions, and the tail of the true state. -/
theorem removedBlock {E : Type*} [NormedAddCommGroup E] (v w t : E)
    (old cap tail : ℝ)
    (hv : ‖v‖ ≤ old) (hw : ‖w‖ ≤ cap) (ht : ‖t‖ ≤ tail) :
    ‖v + w + t‖ ≤ old + (cap + tail) := by
  have h := norm_add_le (v+w) t
  linarith [norm_add_le v w]

/-- The old removed error enters in quadrature with the kept error.
    There is no multiplicative amplification in this bound. -/
theorem combineSquaredLoss (kept old lost slack dist : ℝ)
    (ho : 0 ≤ old) (hl : 0 ≤ lost) (hs : 0 ≤ slack) (hd : 0 ≤ dist)
    (hpart : kept ^ 2 + old ^ 2 ≤ dist ^ 2)
    (hres : lost ≤ old + slack) :
    kept ^ 2 + lost ^ 2 ≤ (dist + slack) ^ 2 := by
  have step : old ≤ dist := by
    by_contra! h
    nlinarith [sq_nonneg kept, mul_pos (sub_pos.mpr h) (show 0 < old + dist by linarith)]
  nlinarith [mul_nonneg hs (sub_nonneg.mpr step),
    mul_nonneg (sub_nonneg.mpr hres) (show 0 ≤ old + slack + lost by linarith)]

#print axioms removedBlock
#print axioms combineSquaredLoss

end StablePrefixProjection
