import PhysicalPnp.TourSwitchLaneDialogue
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Rank

/-! The disjointness matrix on all binary masks has an explicit inverse over
the two-element field. This determines the minimum exact factor width even
when the factors take arbitrary values in that field. -/
namespace PhysicalPnp.TourSwitchDisjointRank

open TourSwitchLaneDialogue (Mask apart)
open scoped BigOperators

instance decidableApart (x y : Mask b) : Decidable (apart x y) :=
  inferInstanceAs (Decidable (∀ i, x i = true → y i = false))

private def avoids (a b : Bool) : ZMod 2 := if a = true → b = false then 1 else 0
private def covers (a b : Bool) : ZMod 2 := if a = true ∨ b = true then 1 else 0

def matrix (b : ℕ) : Matrix (Mask b) (Mask b) (ZMod 2) :=
  fun x y => ∏ i, avoids (x i) (y i)

def unionMatrix (b : ℕ) : Matrix (Mask b) (Mask b) (ZMod 2) :=
  fun y z => ∏ i, covers (y i) (z i)

theorem entry (x y : Mask b) :
    matrix b x y = if apart x y then 1 else 0 := by
  simp only [matrix, avoids, Fintype.prod_boole, apart]
  split_ifs <;> rfl

theorem union_entry (y z : Mask b) :
    unionMatrix b y z = if ∀ i, y i = true ∨ z i = true then 1 else 0 := by
  simp only [unionMatrix, covers, Fintype.prod_boole]
  split_ifs <;> rfl

private theorem one_bit (a c : Bool) :
    (∑ h : Bool, avoids a h * covers h c) = if a = c then 1 else 0 := by
  cases a <;> cases c <;> decide +kernel

/-- Summing the product over the entire intermediate mask factors into the
one-bit identity at every coordinate. This includes the empty mask. -/
theorem disjoint_mul_union (b : ℕ) : matrix b * unionMatrix b = 1 := by
  ext x z
  simp only [Matrix.mul_apply, matrix, unionMatrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (h : Bool) => avoids (x i) h * covers h (z i))]
  simp only [one_bit, Fintype.prod_boole, Matrix.one_apply, funext_iff]
  split_ifs <;> rfl

theorem union_mul_disjoint (b : ℕ) : unionMatrix b * matrix b = 1 :=
  Matrix.mul_eq_one_comm.mp (disjoint_mul_union b)

theorem rank_eq (b : ℕ) : (matrix b).rank = 2^b := by
  have lower := Matrix.rank_mul_le_left (matrix b) (unionMatrix b)
  rw [disjoint_mul_union, Matrix.rank_one] at lower
  simpa only [Mask, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    le_antisymm (matrix b).rank_le_card_width lower

theorem factor_width_matrix {S : Type*} [Fintype S] (left : Mask b → S → ZMod 2)
    (right : S → Mask b → ZMod 2)
    (factor : ∀ x y, matrix b x y = ∑ s, left x s * right s y) :
    2^b ≤ Fintype.card S := by
  let A : Matrix (Mask b) S (ZMod 2) := left
  let B : Matrix S (Mask b) (ZMod 2) := right
  have eq : matrix b = A * B := Matrix.ext factor
  rw [←rank_eq b, eq]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Every exact binary-field factorization on the full disjointness promise
requires at least one intermediate index per possible input mask. -/
theorem factor_width {S : Type*} [Fintype S] (left : Mask b → S → ZMod 2)
    (right : S → Mask b → ZMod 2)
    (factor : ∀ x y, (if apart x y then (1 : ZMod 2) else 0) =
      ∑ s, left x s * right s y) :
    2^b ≤ Fintype.card S :=
  factor_width_matrix left right (fun x y => (entry x y).trans (factor x y))

end PhysicalPnp.TourSwitchDisjointRank
