import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Basic

namespace RootAssignment

open Finset

variable {ι κ R : Type*} [DecidableEq ι]

theorem one_match [CommRing R] (X T : Finset ι) (w : ι → R)
    {j : ι} (hx : j ∈ X) (ht : j ∉ T) (e : w j = -1) :
    (∑ S ∈ X.powerset with T ⊆ S, ∏ i ∈ S, w i) = 0 := by
  rw [sum_filter]
  have split : X.powerset = (insert j (X.erase j)).powerset := by rw [insert_erase hx]
  rw [split, sum_powerset_insert (not_mem_erase j X), ← sum_add_distrib]
  apply sum_eq_zero
  intro S hs
  have ne : j ∉ S := fun h => (not_mem_erase _ _) (mem_powerset.mp hs h)
  have part : T ⊆ insert j S ↔ T ⊆ S := by
    refine ⟨fun h i hi => ?_, fun h => Subset.trans h (subset_insert _ _)⟩
    rcases mem_insert.mp (h hi) with e'|h'
    · subst i; exact False.elim (ht hi)
    · exact h'
  by_cases h : T ⊆ S <;> simp [part, prod_insert ne, e, h]

/-- c is the coefficient function supported on zero sums. Orthogonality
gives its multiple by the number of characters. The same weights work
for all the monomials, including the empty one. -/
theorem incidence [CommRing R] [IsDomain R] (X T : Finset ι) (J : Finset κ)
    (w : κ → ι → R) (c : Finset ι → R) (r : R) (nz : r ≠ 0)
    (orth : ∀ S ∈ X.powerset, r * c S = ∑ a ∈ J, ∏ i ∈ S, w a i)
    (hit : ∀ a ∈ J, ∃ j ∈ X, j ∉ T ∧ w a j = -1) :
    (∑ S ∈ X.powerset with T ⊆ S, c S) = 0 := by
  apply (mul_eq_zero.mp (show r * (∑ S ∈ X.powerset with T ⊆ S, c S) = 0 from ?_)).resolve_left nz
  rw [Finset.mul_sum, sum_congr rfl (fun S h => orth S (mem_filter.mp h).1), sum_comm]
  apply sum_eq_zero
  intro a ha
  obtain ⟨j,hx,ht,e⟩ := hit a ha
  exact one_match X T (w a) hx ht e

/-- In the application R consists of cyclotomic integers and f
is an additive coordinate projection, optionally followed by reduction.
It need not be multiplicative. -/
theorem transfer [AddCommMonoid R] {K : Type*} [CommRing K]
    (X : Finset ι) (d : ℕ) (weight : Finset ι → R) (f : R →+ K)
    (unit : f (weight ∅) = 1)
    (zero : ∀ T : Finset ι, T.card ≤ d →
      (∑ S ∈ X.powerset with T ⊆ S, weight S) = 0)
    (mon : Finset (Finset ι)) (deg : ∀ T ∈ mon, T.card ≤ d)
    (a p : Finset ι → K)
    (eval : ∀ S ∈ X.powerset, p S = ∑ T ∈ mon, if T ⊆ S then a T else 0)
    (val : p ∅ ≠ 0) :
    ∃ S ∈ X.powerset, S ≠ ∅ ∧ weight S ≠ 0 ∧ p S ≠ 0 := by
  have ann : (∑ S ∈ X.powerset, f (weight S) * p S) = 0 := by
    rw [sum_congr rfl (fun S h => congrArg (f (weight S) * ·) (eval S h))]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro T ht
    simp_rw [mul_ite_zero, ← sum_filter, ← sum_mul, ← map_sum, zero T (deg T ht),
      map_zero, zero_mul]
  classical
  by_contra none
  rw [sum_eq_single_of_mem ∅ (by simp), unit, one_mul] at ann
  · exact val ann
  intro S hs ne
  by_cases e : weight S = 0
  · simp [e]
  have z : p S = 0 := by
    by_contra nz
    exact none ⟨S,hs,ne,e,nz⟩
  simp [z]

#print axioms one_match
#print axioms incidence
#print axioms transfer

end RootAssignment
