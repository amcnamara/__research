import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
The two complex numbers at a position are complementary minors,
including the cofactor sign and the positive real column scalings.
The diagonal product has norm d. The signed sum vanishes by
expanding the determinant of the all-failing clause.
-/
namespace PairedClause

open Finset

lemma onePair (a b : ℂ) : 2 * ‖a*b‖ ≤ ‖a‖^2 + ‖b‖^2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem rowPrice (a b : Fin 3 → ℂ) (d : ℝ)
    (diag : ‖a 0*b 0‖ = d)
    (singular : a 0*b 0 + a 1*b 1 + a 2*b 2 = 0) :
    4*d ≤ ∑ i : Fin 3, (‖a i‖^2 + ‖b i‖^2) := by
  have e : a 0*b 0 = -(a 1*b 1 + a 2*b 2) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact singular
  have h : d ≤ ‖a 1*b 1‖ + ‖a 2*b 2‖ := by
    rw [← diag, e, norm_neg]
    exact norm_add_le _ _
  rw [Fin.sum_univ_three]
  linarith only [h,diag, onePair (a 0) (b 0), onePair (a 1) (b 1),
    onePair (a 2) (b 2)]

theorem price (a b : Fin 3 → Fin 3 → ℂ) (d : ℝ)
    (diag : ∀ i, ‖a i 0*b i 0‖ = d)
    (singular : ∀ i, a i 0*b i 0 + a i 1*b i 1 + a i 2*b i 2 = 0) :
    12*d ≤ ∑ i : Fin 3, ∑ j : Fin 3, (‖a i j‖^2 + ‖b i j‖^2) := by
  have h (i : Fin 3) := rowPrice (a i) (b i) d (diag i) (singular i)
  rw [Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

#print axioms price
end PairedClause
