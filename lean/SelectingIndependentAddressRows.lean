import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Extend a tuple of challenges outside the concurrent spans.
A is the set of potential challenges. S can be chosen after fixing
the public tables. The cardinal bound on each fibre refers to A.
-/
namespace AddressFibres

open Finset

variable {I U V : Type*} [DecidableEq U] [DecidableEq V]

theorem one_block (A : Finset U) (g : U → V) (D : Finset V)
    {cap : ℕ} (h : ∀ z, (A.filter fun u => g u = z).card ≤ cap) :
    (A.filter fun u => g u ∈ D).card ≤ D.card * cap := by
  let fib (z : V) := A.filter fun u => g u = z
  have sub : (A.filter fun u => g u ∈ D) ⊆ D.biUnion fib := by
    intro u hu
    obtain ⟨hA, hD⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨g u, hD, mem_filter.mpr ⟨hA, rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _z ∈ D, cap := sum_le_sum fun z _ => h z
    _ = _ := by simp

theorem simultaneous (A S : Finset U) (blocks : Finset I) (g : I → U → V)
    (D : I → Finset V) {cap r : ℕ} (inclusion : S ⊆ A)
    (fib : ∀ i ∈ blocks, ∀ z, (A.filter fun u => g i u = z).card ≤ cap)
    (small : ∀ i ∈ blocks, (D i).card ≤ r)
    (density : blocks.card * (r * cap) < S.card) :
    ∃ u ∈ S, ∀ i ∈ blocks, g i u ∉ D i := by
  let bad (i : I) := A.filter fun u => g i u ∈ D i
  have count : (blocks.biUnion bad).card < S.card := by
    calc
      _ ≤ ∑ i ∈ blocks, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ blocks, r * cap := sum_le_sum fun i hi =>
        (one_block A (g i) (D i) (fib i hi)).trans (Nat.mul_le_mul_right _ (small i hi))
      _ = blocks.card * (r * cap) := by simp
      _ < _ := density
  obtain ⟨u, hu, clean⟩ := not_subset.mp (show ¬S ⊆ blocks.biUnion bad from
    fun h => Nat.not_lt_of_ge (card_le_card h) count)
  exact ⟨u, hu, fun i hi h => clean (mem_biUnion.mpr
      ⟨i, hi, mem_filter.mpr ⟨inclusion hu, h⟩⟩)⟩

#print axioms one_block
#print axioms simultaneous
end AddressFibres
