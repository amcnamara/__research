import Mathlib.Data.Matrix.Mul

/- The integer split and the separating restrictions are independently
   checked on each socket list. This deduction is characteristic free. -/
namespace FrozenPairTable
open Matrix

variable {n a r R : Type} [Fintype n] [Fintype a] [Fintype r] [DecidableEq n] [CommRing R]
variable {M : Matrix r n R} {K : Matrix n r R} {U : Matrix n a R}
    {H : Matrix a n R} {B : Matrix n n R}

theorem compress (split : K * M + U * H = 1) (zero : M * B = 0)
    (symm : Bᵀ = B) : U * (H * B * Hᵀ) * Uᵀ = B := by
  have left : U * H * B = B := by
    have h := congrArg (fun t : Matrix n n R => t * B) split
    change (K * M + U * H) * B = 1 * B at h
    rwa [Matrix.add_mul, Matrix.mul_assoc K, zero, Matrix.mul_zero,
      zero_add, Matrix.one_mul] at h
  have right := congrArg Matrix.transpose left
  change (U * H * B)ᵀ = Bᵀ at right
  rw [Matrix.transpose_mul, Matrix.transpose_mul, symm] at right
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left, Matrix.mul_assoc]
  exact right

theorem freeze (split : K * M + U * H = 1) (zero : M * B = 0)
    (symm : Bᵀ = B) (joint : n → n → Prop)
    (excl : ∀ i j, joint i j → B i j = 0)
    (separate : ∀ Z : Matrix a a R, Zᵀ = Z →
      (∀ i j, joint i j → (U * Z * Uᵀ) i j = 0) → Z = 0) :
    B = 0 := by
  have h := compress split zero symm
  have clear : H * B * Hᵀ = 0 := by
    apply separate
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, symm,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    · rw [h]
      exact excl
  rw [clear, Matrix.mul_zero, Matrix.zero_mul] at h
  exact h.symm

#print axioms compress
#print axioms freeze
end FrozenPairTable
