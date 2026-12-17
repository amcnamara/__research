import Mathlib

namespace AllThreeSingletonsInTheHashedClause
open Finset

/-- Specialize to a binary group algebra. Each translate is an involution. -/
theorem convolution {R I : Type*} [CommSemiring R] [CharP R 2]
    (S : Finset I) (w t : I → R) (h : ∀ i ∈ S, t i ^ 2 = 1) :
    (∑ i ∈ S, w i * t i) ^ 2 = (∑ i ∈ S, w i) ^ 2 := by
  rw [sum_pow_char, sum_pow_char]
  exact sum_congr rfl (fun i hi => by rw [mul_pow, h i hi, mul_one])

/-- Two active singletons separated by a cut and an absent zero corner
preclude a product across that cut. -/
theorem twoSides {K : Type*} [Field K] (l r p q : K)
    (forbidden : l*r = 0) (left : p*r ≠ 0) (right : l*q ≠ 0) : False := by
  rcases mul_eq_zero.mp forbidden with eq | eq
  · exact right (by rw [eq, zero_mul])
  · exact left (by rw [eq, mul_zero])

/-- Each noncritical clause can be shortened if a singleton is missing. -/
theorem shorten {I : Type*} (S : Set (Set I)) (v : Set I) (i : I)
    (allowed : v ∈ S) (trueRow : v.Nonempty) (missing : {i} ∉ S) :
    ∃ a ∈ v, a ≠ i := by
  by_contra! h
  obtain ⟨u,hu⟩ := trueRow
  have eq : v = {i} := by
    ext a
    simp only [Set.mem_singleton_iff]
    exact ⟨h a, fun e => (e.trans (h u hu).symm).symm ▸ hu⟩
  exact missing (eq ▸ allowed)

/-- z exceptional factors, u good centers before reserving their images,
b retained centers. -/
theorem packing (k z u b d : ℕ) (spread : k ≤ 2 * (13*u))
    (used : u ≤ b + 4*z) (zeroBound : z ≤ d) (otherBound : b ≤ d) :
    k ≤ 130*d := by omega

#print axioms convolution
#print axioms twoSides
#print axioms shorten
#print axioms packing
end AllThreeSingletonsInTheHashedClause
