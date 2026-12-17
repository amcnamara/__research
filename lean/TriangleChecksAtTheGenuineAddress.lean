import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
The parity graph of the second conditions in an affine replacement.
A flag i has a demand sum(B i j) = 1 at a rejected edge value or at
a check with no dependence on the cut. The checks on each colour are
shown to be autonomous in the application, with an acyclic graph.
-/
namespace TriangleChecksAtTheGenuineAddress
open Finset

variable {I : Type*} [DecidableEq I]

def hasTargets (B : I → I → ZMod 2) (S : Finset I) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, B i j ≠ 0

/-- A minimal nonempty set having no sink has exactly one successor per
vertex. It therefore simultaneously meets every active parity demand. -/
theorem minimalDemand (B : I → I → ZMod 2) (S : Finset I)
    (active : hasTargets B S)
    (minimal : ∀ T : Finset I, T ⊂ S → ¬ hasTargets B T) :
    ∀ i ∈ S, ∑ j ∈ S, B i j = 1 := by
  classical
  have ht (y : ↥S) : ∃ x : ↥S, ∀ j ∈ S, B x j ≠ 0 → j = y := by
    by_contra! no
    apply minimal (S.erase y) (erase_ssubset y.property)
    constructor
    · obtain ⟨j, hj, -, h⟩ := no y
      exact ⟨j, mem_erase.mpr ⟨h, hj⟩⟩
    · intro i hi
      obtain ⟨j, hj, h, h'⟩ := no ⟨i, (mem_erase.mp hi).2⟩
      exact ⟨j, mem_erase.mpr ⟨h', hj⟩, h⟩
  choose pred hp using ht
  have inj : Function.Injective pred := by
    intro x y h
    obtain ⟨j, hj, b⟩ := active.2 _ (pred x).property
    exact Subtype.ext ((hp x j hj b).symm.trans (hp y j hj (h ▸ b)))
  intro i hi
  obtain ⟨x, he⟩ := Finite.surjective_of_injective inj (⟨i, hi⟩ : ↥S)
  have h (j) (hj : j ∈ S) (b : B i j ≠ 0) : j = x :=
    hp x j hj (by rw [he]; exact b)
  obtain ⟨j, hj, b⟩ := active.2 i hi
  rw [h j hj b] at b
  rw [sum_eq_single_of_mem x.val x.property]
  · have z : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact z _ b
  · intro u hu hn
    by_contra b'
    exact hn (h u hu b')

/-- The parity test on all subsets suffices to obtain a sink in every
nonempty induced graph, even if every entry of B can be read. -/
theorem admitsSink (B : I → I → ZMod 2) (S : Finset I)
    (no : ∀ T : Finset I, T ⊆ S → T.Nonempty →
       ¬ (∀ i ∈ T, ∑ j ∈ T, B i j = 1)) (h : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, B i j = 0 := by
  classical
  by_contra! bad
  let U := S.powerset.filter (hasTargets B)
  have hu : U.Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h, bad⟩⟩
  obtain ⟨T, hT, minT⟩ := exists_min_image U Finset.card hu
  have ht := mem_filter.mp hT
  have st := mem_powerset.mp ht.1
  apply no T st ht.2.1
  apply minimalDemand B T ht.2
  intro V hv ok
  have vs := Subset.trans hv.1 st
  exact (not_lt.mpr (minT V (mem_filter.mpr ⟨mem_powerset.mpr vs, ok⟩)))
    (card_lt_card hv)

#print axioms minimalDemand
#print axioms admitsSink
end TriangleChecksAtTheGenuineAddress
