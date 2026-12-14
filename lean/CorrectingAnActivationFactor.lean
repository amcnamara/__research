import Mathlib.Data.Matrix.Basic

/- Exact correction of the two blocks of a rounded right factor.
   The assumptions are the two pivot identities, not exactness of the rounded product. -/

namespace CorrectingAnActivationFactor

variable {F : Type} [Ring F] {ι ν κ δ χ : Type} [Fintype ι] [Fintype ν] [Fintype κ] [Fintype δ]
  [DecidableEq ν] [DecidableEq κ] [DecidableEq δ]

def projected (A : Matrix ι ν F) (G : Matrix ν δ F) (S : Matrix δ ν F) :=
  A * (1 - G * S)

omit [Fintype ι] in
theorem kill (A : Matrix ι ν F) (G : Matrix ν δ F) (S : Matrix δ ν F)
    (unit : S * G = 1) : projected A G S * G = 0 := by
  rw [projected, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, unit, Matrix.mul_one, sub_self, Matrix.mul_zero]

def repair (Z : Matrix ι ν F) (C : Matrix ν κ F) (B : Matrix ι κ F)
    (R : Matrix κ ι F) (T : Matrix κ κ F) :=
  Z + ((B - Z * C) * T) * (R * Z)

theorem exact (A : Matrix ι ν F) (C : Matrix ν κ F) (B : Matrix ι κ F)
    (G : Matrix ν δ F) (S : Matrix δ ν F) (R : Matrix κ ι F) (T : Matrix κ κ F)
    (Q : Matrix κ χ F) (E : Matrix δ χ F)
    (unit : S * G = 1) (pivot : T * (R * (projected A G S * C)) = 1) :
    repair (projected A G S) C B R T * (C * Q + G * E) = B * Q := by
  let Z := projected A G S
  have null : Z * G = 0 := kill A G S unit
  have core : repair Z C B R T * C = B := by
    rw [repair, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, pivot, Matrix.mul_one, add_sub_cancel]
  have keep : repair Z C B R T * G = 0 := by
    rw [repair, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, null, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, core, ← Matrix.mul_assoc, keep,
    Matrix.zero_mul, add_zero]

#print axioms kill
#print axioms exact

end CorrectingAnActivationFactor
