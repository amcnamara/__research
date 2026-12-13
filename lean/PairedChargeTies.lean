import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

open Finset
namespace PairedChargeTies

theorem ties_count {n k h : ℕ} (hk : k ≤ n) (balance : n - k + 3*h = n) :
    k = 3*h ∧ k%3 = 0 ∧ k/3 = h := by
  omega

theorem count_selected {n : ℕ} (chosen : Finset ℕ) (left right : ℕ → Fin n)
    (ties live : Finset (Fin n))
    (ternary : ∀ x, (chosen.filter fun e => left e = x).card =
      (if x ∈ ties then 0 else 1) + (if x ∈ live then 3 else 0))
    (quinary : ∀ y, (chosen.filter fun e => right e = y).card = 1) :
    ties.card = 3 * live.card ∧ ties.card%3 = 0 ∧ ties.card/3 = live.card := by
  have same := sum_card_fiberwise_eq_card_filter chosen univ left
  have need := sum_card_fiberwise_eq_card_filter chosen univ right
  simp [ternary, sum_add_distrib] at same
  simp [quinary] at need
  have a : ∑ x : Fin n, (if x ∈ ties then 0 else (1:ℕ)) = n - ties.card := by
    have h (x : Fin n) : (if x ∈ ties then 0 else (1:ℕ)) =
        (if x ∉ ties then 1 else 0) := by by_cases e : x ∈ ties <;> simp [e]
    simp_rw [h]
    rw [← sum_filter, show univ.filter (fun x => x ∉ ties) = univ \ ties by ext; simp]
    simp [card_sdiff (subset_univ ties)]
  have b : ∑ x : Fin n, (if x ∈ live then 3 else (0:ℕ)) = 3 * live.card := by
    rw [← sum_filter, show univ.filter (fun x => x ∈ live) = live by ext; simp]
    simp [Nat.mul_comm]
  have cap : ties.card ≤ n := by simpa using card_le_univ ties
  rw [a,b] at same
  exact ties_count cap (same.trans need.symm)

theorem change_target (hits : ℕ) (h : hits ≤ 3) :
    ((3 + hits + 2) % 3 = 0 ↔ hits = 1) ∧
    ((3 + hits) % 3 = 0 ↔ hits = 0 ∨ hits = 3) ∧
    ((3 + hits + 1) % 5 = 0 ↔ hits = 1) := by omega

#print axioms count_selected
#print axioms change_target

end PairedChargeTies
