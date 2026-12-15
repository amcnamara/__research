import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Charge one positive cq block to its trace. The reference may be singular.
The equation R B = A is supplied on the common support. -/
namespace HolevoAdviceBlocks
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

lemma nonneg_trace {A : M} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [trace, Complex.re_sum]
  refine Finset.sum_nonneg ?_
  intro i _
  simpa [← Pi.single_star] using hA.re_dotProduct_nonneg (Pi.single i 1)

theorem blocks {A R B : M} (hA : A.PosSemidef)
    (hs : (R - A).PosSemidef) (eq : R * B = A) :
    (A - A * B).PosSemidef := by
  have h := (hA.conjTranspose_mul_mul_same (1 - B)).add
    (hs.conjTranspose_mul_mul_same B)
  suffices id : (1 - B)ᴴ * A * (1 - B) + Bᴴ * (R - A) * B = A - A * B from id ▸ h
  rw [conjTranspose_sub, conjTranspose_one]
  calc
    _ = A - A * B + Bᴴ * (R * B - A) := by noncomm_ring
    _ = _ := by rw [eq, sub_self, mul_zero, add_zero]

theorem scaled {A R : M} {d : ℝ} (hd : 0 < d)
    (hA : A.PosSemidef) (hR : R.PosDef) (hs : (d • R - A).PosSemidef) :
    (A * A * R⁻¹).trace.re ≤ d * A.trace.re := by
  have he : R * (R⁻¹ * A) = A := by
    rw [← mul_assoc, mul_nonsing_inv _ hR.det_pos.ne'.isUnit, one_mul]
  have hB : (d • R) * (d⁻¹ • (R⁻¹ * A)) = A := by
    rw [smul_mul, Matrix.mul_smul, he, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have h := nonneg_trace (blocks hA hs hB)
  rw [trace_sub, Matrix.mul_smul, trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [trace_mul_cycle', ← Matrix.mul_assoc] at h
  exact (inv_mul_le_iff₀ hd).mp (sub_nonneg.mp h)

end HolevoAdviceBlocks
#print axioms HolevoAdviceBlocks.blocks
#print axioms HolevoAdviceBlocks.scaled
