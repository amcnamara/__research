import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.ByContra

namespace OneOrigin

open Finset

/-- A rejected check can be tightened arbitrarily. It suffices that
one origin is mandatory and each nonzero shift infrequently survives. -/
theorem translate {Y V K : Type*} [Fintype Y] [Nonempty Y] [Fintype V]
    [DecidableEq V] [AddCommMonoid K] [One K]
    (o : V) (pass : Y → V → ℕ)
    (cost : ∀ u, u ≠ o → (∑ y, pass y u) * Fintype.card V ≤ Fintype.card Y) :
    ∃ y, (∀ u, u ≠ o → pass y u = 0) ∧
      ∀ answer : V → K, answer o = 1 →
        (∀ u, u ≠ o → pass y u = 0 → answer u = 0) → ∑ u, answer u = 1 := by
  let S := (univ : Finset V).erase o
  have hS : S.card < Fintype.card V := by
    have ho : o ∈ (univ : Finset V) := mem_univ _
    simpa [S] using card_erase_lt_of_mem ho
  have hsum : ∑ y, ∑ u ∈ S, pass y u < Fintype.card Y := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Fintype.card V))
    rw [sum_comm, sum_mul]
    calc
      _ ≤ ∑ _ ∈ S, Fintype.card Y := by
        exact sum_le_sum fun u hu => cost u (mem_erase.mp hu).1
      _ = S.card * Fintype.card Y := by simp
      _ < Fintype.card Y * Fintype.card V := by
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_left hS Fintype.card_pos
  have ex : ∃ y, ∑ u ∈ S, pass y u = 0 := by
    by_contra! h
    have lower : ∑ _ : Y, (1 : ℕ) ≤ ∑ y, ∑ u ∈ S, pass y u :=
      sum_le_sum fun y _ => Nat.one_le_iff_ne_zero.mpr (h y)
    simp at lower
    exact (not_lt.mpr lower) hsum
  obtain ⟨y, hy⟩ := ex
  have all (u : V) (ne : u ≠ o) : pass y u = 0 := by
    have mem : u ∈ S := mem_erase.mpr ⟨ne, mem_univ _⟩
    exact Nat.eq_zero_of_le_zero (hy ▸ single_le_sum (f := pass y) (fun _ _ => Nat.zero_le _) mem)
  refine ⟨y, all, ?_⟩
  intro answer base kill
  rw [sum_eq_single_of_mem o (mem_univ _) (fun u _ hu => kill u hu (all u hu)), base]

#print axioms translate

end OneOrigin
