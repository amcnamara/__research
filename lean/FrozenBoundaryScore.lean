import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FrozenBoundaryScore

variable {X Y L : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Cut propagation preserves each computational label on the frozen boundary. -/
def Preserves (p : X → L) (U : Matrix X X ℂ) : Prop :=
  ∀ i j, p i ≠ p j → U i j = 0

theorem pullback (p : X → L) (U : Matrix X X ℂ)
    (hU : Preserves p U) (d : X → ℂ) :
    Preserves p (U.conjTranspose * (Matrix.diagonal d * U)) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_mul]
  by_cases hki : p k = p i
  · rw [hU k j (hki ▸ hij), mul_zero, mul_zero]
  · rw [hU k i hki, star_zero, zero_mul]

/-- The update on the complement may depend on the entire frozen label. -/
def controlled (p : X → L) (b : L → Matrix Y Y ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun u v => if u.1 = v.1 then b (p u.1) u.2 v.2 else 0

def inside (a : Matrix X X ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun u v => if u.2 = v.2 then a u.1 v.1 else 0

theorem commutes (p : X → L) (U : Matrix X X ℂ)
    (hU : Preserves p U) (d : X → ℂ) (b : L → Matrix Y Y ℂ) :
    let S := inside (Y := Y) (U.conjTranspose * (Matrix.diagonal d * U))
    S * controlled p b = controlled p b * S := by
  let A := U.conjTranspose * (Matrix.diagonal d * U)
  change inside A * controlled p b = controlled p b * inside A
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [Matrix.mul_apply, inside, controlled, Fintype.sum_prod_type, ite_mul, mul_ite]
  by_cases hij : p i = p j
  · rw [hij, mul_comm]
  · have h : A i j = 0 := pullback p U hU d i j hij
    rw [h, zero_mul, mul_zero]

#print axioms pullback
#print axioms commutes

end FrozenBoundaryScore
