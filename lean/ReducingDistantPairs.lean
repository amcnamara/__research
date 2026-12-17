import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A contradiction on the locked false literals and the remaining pairs.
The two components are ordered according to the true word, only for
the proof. W is the signed row space. V contains previous reductions.
-/

namespace ReducingDistantPairs

variable {I : Type*}
abbrev Bit := ZMod 2
abbrev Row (I : Type*) := (I → Bit) × (I → Bit)

theorem progress (W V : Submodule Bit (Row I))
    (outside P : Finset I) (delta partner : I → I → Bit)
    (b : I → Bit)
    (conflict : ((∑ i ∈ P, delta i), b) ∈ W)
    (choice : ∀ i ∈ P, (delta i, partner i) ∈ W)
    (paired : ∀ i ∈ P, (∑ j ∈ outside, partner i j) = 0)
    (odd : (∑ j ∈ outside, b j) = 1)
    (seen : ∀ z ∈ V, ∀ j ∈ outside, z.2 j = 0) :
    ∃ f : I → Bit, (0, f) ∈ W ∧ (0, f) ∉ V ∧
        (∑ j ∈ outside, f j) = 1 := by
  have ss : (∑ i ∈ P, ((delta i, partner i) : Row I)) ∈ W :=
    W.sum_mem choice
  have par : (∑ j ∈ outside, (∑ i ∈ P, partner i) j) = 0 := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero paired
  let f := b - ∑ i ∈ P, partner i
  have mass : (∑ j ∈ outside, f j) = 1 := by
    simp only [f, Pi.sub_apply, Finset.sum_sub_distrib, odd, par, sub_zero]
  refine ⟨f, ?_, ?_, mass⟩
  · have sub := W.sub_mem conflict ss
    rw [← prod_mk_sum P delta partner] at sub
    simpa [Prod.mk_sub_mk, f] using sub
  · intro h
    have zero : (∑ j ∈ outside, f j) = 0 := Finset.sum_eq_zero (seen (0, f) h)
    exact one_ne_zero (mass.symm.trans zero)

#print axioms progress

end ReducingDistantPairs
