import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

namespace RandomScanPassage

variable {X G : Type} [Fintype X]

/-- A linear map on entries of a possibly subnormalized matrix. -/
def update {R : Type} [CommSemiring R] (K : X → X → X → X → R)
    (a : X → X → R) (x y : X) := ∑ i, ∑ j, K x y i j * a i j

/-- Simultaneous reindexing at the two ends respects a branch update. -/
theorem update_fixed {R : Type} [CommSemiring R] (e : X ≃ X)
    (K : X → X → X → X → R) (a : X → X → R)
    (h : ∀ x y i j, K (e x) (e y) (e i) (e j) = K x y i j)
    (f : ∀ x y, a (e x) (e y) = a x y) (x y : X) :
    update K a (e x) (e y) = update K a x y := by
  unfold update
  rw [← Equiv.sum_comp e (fun i => ∑ j, K (e x) (e y) i j * a i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e (fun j => K (e x) (e y) (e i) j * a (e i) j)]
  simp only [h, f]

variable [Fintype G]

/-- Compare the actual mass of an outcome with the average prize
    after applying a family of permutations. -/
theorem branch (p win : X → ℝ) (move : G → X ≃ X) (bound : ℝ)
    (h : ∀ x, 0 ≤ p x)
    (invariant : ∀ g x, p (move g x) = p x)
    (control : ∀ x, ∑ g, win (move g x) ≤ bound) :
    (Fintype.card G : ℝ) * ∑ x, p x * win x ≤ (∑ x, p x) * bound := by
  have one (g : G) : (∑ x, p x * win (move g x)) = ∑ x, p x * win x := by
    have eq := Equiv.sum_comp (move g) (fun x => p x * win x)
    simp only [invariant] at eq
    exact eq
  calc
    _ = ∑ g : G, ∑ x, p x * win (move g x) := by simp [one]
    _ = ∑ x, p x * ∑ g, win (move g x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (control x) (h x)

#print axioms update_fixed
#print axioms branch
end RandomScanPassage
