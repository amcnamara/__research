import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ProjectedAffineMask

open Polynomial

/-- One evaluation avoids all nonzero differences in the specified list. -/
theorem avoid {K I : Type*} [Field K] [Fintype K] (events : Finset I)
    (p : I → Polynomial K) (n : ℕ)
    (nz : ∀ i ∈ events, p i ≠ 0)
    (deg : ∀ i ∈ events, (p i).natDegree ≤ n)
    (room : events.card * n < Fintype.card K) :
    ∃ a : K, ∀ i ∈ events, (p i).eval a ≠ 0 := by
  classical
  let rootsAt := fun i => (p i).roots.toFinset
  have small : (events.biUnion rootsAt).card ≤ events.card * n := by
    apply Finset.card_biUnion_le_card_mul
    intro i hi
    apply le_trans _ (deg i hi)
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    exact Multiset.mem_toFinset.mp (Finset.mem_def.mpr hx)
  by_contra missing
  have all : Finset.univ ⊆ events.biUnion rootsAt := by
    intro a _
    by_contra h
    apply missing
    refine ⟨a, fun i hi zero => ?_⟩
    apply h
    exact Finset.mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr
      (Polynomial.mem_roots'.mpr ⟨nz i hi,zero⟩)⟩
  have c := (Finset.card_le_card all).trans small
  rw [Finset.card_univ] at c
  exact (Nat.not_le_of_lt room) c

/-- If an active generator forces a vector outside U into the trial image,
    a separating evaluation discards the trial. -/
theorem forceZero {G V W : Type*} (U : Set V) (pick : G → V)
    (proj : V → W) (outside : ∀ g, pick g ∉ U → proj (pick g) ∉ proj '' U)
    (trial : G → Bool) (hit : ∀ g, trial g = true → proj (pick g) ∈ proj '' U)
    (g : G) (other : pick g ∉ U) : trial g = false := by
  cases h : trial g with
  | false => rfl
  | true => exact False.elim (outside g other (hit g h))

#print axioms avoid
#print axioms forceZero

end ProjectedAffineMask
