import Mathlib

/-! Rank cost of all complementary moment blocks, and the two local
identities on the private clause names. -/
namespace MeasuringAllDegreesOnTheOddSupport
open Matrix
abbrev Bit := ZMod 2

/-- Each paired column is chosen by solving within its diagonal block.
Order the selected rows by decreasing degree so the product is upper triangular.
The intermediate coordinates are just the odd syndromes. -/
theorem charge {n : ℕ} {S : Type} [Fintype S]
    (U : Matrix (Fin n) S Bit) (V : Matrix S (Fin n) Bit)
    (diag : ∀ i, (U * V) i i = 1)
    (zero : ∀ i j, j < i → (U * V) i j = 0) : n ≤ Fintype.card S := by
  have tri : (U * V).BlockTriangular id := fun i j h => zero i j h
  have d : (U * V).det = 1 := by rw [det_of_upperTriangular tri]; simp [diag]
  have inv : IsUnit (U * V) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [d]; exact isUnit_one)
  have le := (rank_mul_le_left U V).trans (rank_le_card_width U)
  rwa [rank_of_isUnit _ inv, Fintype.card_fin] at le

/-- Both names selected. -/
theorem both (a b c : Bit) :
    (0 + a*b)*(0*c) + (1 + a*b)*(1*c) = c + a*b*c := by ring

def shift (a b c : Bit) (w : Bit × Bit × Bit) : Bit × Bit × Bit :=
  (w.1 + a*w.2.1, w.2.1 + b*w.2.2, w.2.2 + c*w.1)

/-- The spoke-and-rim matrix is a bijection unless the clause is false. -/
theorem cycle (a b c : Bit) :
    (∀ w : Bit × Bit × Bit,
      shift a b c w = 0 → w = 0) ↔ a*b*c = 0 := by
  revert a b c
  decide

#print axioms charge
#print axioms both
#print axioms cycle
end MeasuringAllDegreesOnTheOddSupport
