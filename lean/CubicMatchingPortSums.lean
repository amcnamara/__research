import Mathlib.Tactic

namespace CubicMatchingPortSums

def indicator {R : Type*} [CommRing R] (x y z : R) : R :=
  1 - (x * (1-y) * (1-z) + (1-x) * y * (1-z) + (1-x) * (1-y) * z)

theorem expand {R : Type*} [CommRing R] [CharP R 2] (x y z : R) :
    indicator x y z = 1 + x + y + z + x * y * z := by
  have h : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
  unfold indicator
  linear_combination (x*y + x*z + y*z - x - y - z - 2*x*y*z) * h

/-- Q consists of derivable quadratics and C of derivable cubics.
Only the two groups used in the first product must be disjoint. -/
theorem partitionedVertex {R ι : Type*} [CommRing R] [CharP R 2]
    (Q C : AddSubgroup R) (p : ι → R) (s t u : Finset ι)
    (sep : Disjoint s t)
    (pairs : ∀ i j, i ≠ j → p i * p j ∈ Q)
    (last : ∀ q ∈ Q, ∀ k, q * p k ∈ C)
    (one : 1 + ∑ i ∈ s, p i + ∑ j ∈ t, p j + ∑ k ∈ u, p k ∈ C) :
    indicator (∑ i ∈ s, p i) (∑ j ∈ t, p j) (∑ k ∈ u, p k) ∈ C := by
  rw [expand]
  apply C.add_mem one
  rw [Finset.mul_sum]
  apply C.sum_mem
  intro k _
  apply last
  rw [Finset.sum_mul]
  apply Q.sum_mem
  intro i hi
  rw [Finset.mul_sum]
  apply Q.sum_mem
  intro j hj
  exact pairs _ _ (fun h => Finset.disjoint_left.mp sep hi (h.symm ▸ hj))

/-- Count distinct destinations before deleting a single hole. -/
theorem threePermutations (t unique neighbors : ℕ) (ht : 2 ≤ t)
    (loss : 4 * unique < t + 4) (inc : 2 * neighbors ≤ 3 * t + unique) :
    8 * neighbors ≤ 15 * t := by omega

#print axioms expand
#print axioms partitionedVertex
#print axioms threePermutations

end CubicMatchingPortSums
