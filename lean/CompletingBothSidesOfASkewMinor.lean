import Mathlib.Data.Matrix.Block

/- Interpolate square roots on the finite union of the two spectra.
   We need the same polynomial on the left and right defects. -/
namespace BothSkewBlocks

open Matrix
open scoped Matrix

variable {R I : Type*} [CommRing R] [StarRing R] [DecidableEq I] [Fintype I]

def poly (X : Matrix I I R) : List R → Matrix I I R
  | [] => 0
  | c :: cs => c • (1 : Matrix I I R) + X * poly X cs

theorem transfer (P : Matrix I I R) (cs : List R) :
    poly (1 - P * Pᴴ) cs * P = P * poly (1 - Pᴴ * P) cs := by
  have h : (1 - P * Pᴴ) * P = P * (1 - Pᴴ * P) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    rw [poly, poly, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, ih,
      ← Matrix.mul_assoc (1 - P * Pᴴ) P, h, Matrix.mul_assoc]

theorem isometry (P Z W : Matrix I I R)
    (hz : Zᴴ = Z) (hw : Wᴴ = W)
    (hl : Z * Z = 1 - P * Pᴴ) (hr : W * W = 1 - Pᴴ * P)
    (hint : Z * P = P * W) :
    fromBlocks P Z (-W) Pᴴ * (fromBlocks P Z (-W) Pᴴ)ᴴ = 1 := by
  have ht := congrArg Matrix.conjTranspose hint
  simp only [Matrix.conjTranspose_mul, hz, hw] at ht
  rw [fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hw, hz,
    Matrix.conjTranspose_conjTranspose, fromBlocks_multiply]
  rw [mul_neg, neg_mul, neg_mul_neg, hl, hr, hint, ht,
    neg_add_cancel, neg_add_cancel, add_sub_cancel, sub_add_cancel, fromBlocks_one]

#print axioms transfer
#print axioms isometry

end BothSkewBlocks
