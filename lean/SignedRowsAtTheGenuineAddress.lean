import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Two parts of the signed incidence test. The first uses columns in the
order given by the actual word. The second uses observable columns only.
-/

namespace SignedRowsAtTheGenuineAddress
open Finset

variable {I R L : Type*} [Fintype I]

/-- In a given row the nonzero entries of a are its initially true literals.
Those of b are the initially false literals. S is the set of flipped sites. -/
def accepts (a b : I → ZMod 2) (S : Set I) : Prop :=
  (∃ i, i ∉ S ∧ a i ≠ 0) ∨ ∃ i, i ∈ S ∧ b i ≠ 0

/-- A nonempty set on which the critical transitions are a permutation
cannot avoid the sites with residual entries. Only the singleton successor
column in each row of the restricted matrix is needed. -/
theorem forcedCycle (a b : R → I → ZMod 2)
    (valid : ∀ r, ∃ i, a r i ≠ 0)
    (uniq : ∀ S : Set I, (∀ r, accepts (a r) (b r) S) → S = ∅)
    (p : I → I → ZMod 2) (bad S : Set I)
    (res : ∀ r j, j ∉ bad → b r j = ∑ i, a r i * p i j)
    (nonempty : S.Nonempty)
    (succ : ∀ i ∈ S, ∃ j ∈ S, p i j = 1 ∧ ∀ h ∈ S, h ≠ i → p h j = 0) :
    (S ∩ bad).Nonempty := by
  classical
  by_contra disj
  have empty : S = ∅ := by
    apply uniq S
    intro r
    by_cases h : ∃ i, i ∉ S ∧ a r i ≠ 0
    · exact Or.inl h
    have active (i : I) (hr : a r i ≠ 0) : i ∈ S := by
      by_contra hi
      exact h ⟨i, hi, hr⟩
    obtain ⟨i, hi⟩ := valid r
    obtain ⟨j, hj, hp, hz⟩ := succ i (active i hi)
    have good : j ∉ bad := fun e => disj ⟨j, hj, e⟩
    refine Or.inr ⟨j, hj, ?_⟩
    rw [res r j good, sum_eq_single i]
    · simpa only [hp, mul_one] using hi
    · intro u _ hne
      by_cases e : a r u = 0
      · rw [e, zero_mul]
      rw [hz u (active u e) hne, mul_zero]
    · simp
  exact nonempty.ne_empty empty

/-- The error vector equals the sum of zero-penalty literal columns.
Here a coefficient is permitted to be nonzero only when its column
certifies an actually true literal in each row it touches. -/
theorem covered (a : R → L → ZMod 2) [Fintype L]
    (b : R → I → ZMod 2) (x : L → ZMod 2) (w : I → ZMod 2)
    (equation : ∀ r, 1 = (∑ j, a r j * x j) + ∑ i, b r i * w i)
    (witness : ∀ i r, w i ≠ 0 → b r i ≠ 0 →
      ∃ j, a r j ≠ 0 ∧ x j ≠ 0) :
    ∀ r, ∃ j, a r j ≠ 0 ∧ x j ≠ 0 := by
  classical
  intro r
  by_contra empty
  have lhs : (∑ j, a r j * x j) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : a r j = 0
    · rw [h, zero_mul]
    have e : x j = 0 := by
      by_contra e
      exact empty ⟨j, h, e⟩
    rw [e, mul_zero]
  have rhs : (∑ i, b r i * w i) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : b r i = 0
    · rw [h, zero_mul]
    have e : w i = 0 := by
      by_contra e
      exact empty (witness i r e h)
    rw [e, mul_zero]
  have h := equation r
  rw [lhs, rhs, zero_add] at h
  exact one_ne_zero h

#print axioms forcedCycle
#print axioms covered
end SignedRowsAtTheGenuineAddress
