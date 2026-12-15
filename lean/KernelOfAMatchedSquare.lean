import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
namespace KernelOfAMatchedSquare

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] (M : Subalgebra ℝ R)

def Null (h : R → ℝ) (x : R) := x ∈ M ∧ ∀ z ∈ M, h (star z * x) = 0

/-- The probe determined by x kills all products of the adjoint space
with the null space, including the noncentral case. -/
theorem probe {h : R → ℝ} {x y k : R} (hx : x ∈ M) (hy : y ∈ M)
    (hk : Null M h k) : h (star x * (star y * k)) = 0 := by
  simpa only [star_mul, mul_assoc] using hk.2 (y*x) (M.mul_mem hy hx)

/-- Pulling the form back by a kernel vector leaves it admissible. -/
theorem conjugate {h : R → ℝ} {x : R} (hx : Null M h x)
    (sym : ∀ a b, h (star a * b) = h (star b * a))
    (pos : ∀ y ∈ M, 0 ≤ h (star y * y)) (y : R) (hy : y ∈ M) :
    h (star x * y * x) = 0 ∧ 0 ≤ h (star x * (star y * y) * x) := by
  constructor
  · rw [mul_assoc, sym]
    exact hx.2 (y*x) (M.mul_mem hy hx.1)
  · simpa only [star_mul, mul_assoc] using pos (y*x) (M.mul_mem hy hx.1)

/-- Minimality is used only against pullbacks by kernel vectors. -/
theorem closed {h : R → ℝ} {x y : R} (hy : Null M h y)
    (transfer : ∀ a ∈ M, h (star x * (star a * a) * x) = 0 → Null M h (a*x))
    (minimal : ∀ a, Null M h a → Null M (fun z => h (star x * z * x)) a) :
    Null M h (y*x) :=
  transfer y hy.1 ((minimal y hy).2 y hy.1)

omit [Algebra ℝ R] in
/-- A complete column cannot lose any coordinate to an admissible test. -/
theorem column {ι : Type*} (s : Finset ι) (f : ι → R) (h : R →+ ℝ)
    (zero : h 1 = 0) (pos : ∀ i ∈ s, 0 ≤ h (star (f i) * f i))
    (id : ∑ i ∈ s, star (f i) * f i = 1) (i : ι) (hi : i ∈ s) :
    h (star (f i) * f i) = 0 := by
  have e : (∑ j ∈ s, h (star (f j) * f j)) = 0 := by
    rw [← map_sum, id, zero]
  exact le_antisymm ((single_le_sum pos hi).trans_eq e) (pos i hi)

#print axioms probe
#print axioms conjugate
#print axioms closed
#print axioms column
end KernelOfAMatchedSquare
