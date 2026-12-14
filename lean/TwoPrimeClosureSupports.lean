import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TwoPrimeClosureSupports
open Finset

/-- Each of two closures contributes a bound on vertices outside it.
The private site we need must be outside both, even if the intersection
of the two fresh sets alone is too small for the one-set incidence test. -/
theorem private_both {V E : Type} [DecidableEq V] (H : Finset E)
    (A B : Finset V) (sites : E → Finset V)
    (ternary : ∀ e ∈ H, (sites e).card = 3)
    (used : ∀ v ∈ A ∪ B, ∃ e ∈ H, v ∈ sites e)
    (growth : 3 * H.card < A.card + B.card) :
    ∃ v ∈ A ∩ B, (H.filter (fun e => v ∈ sites e)).card = 1 := by
  by_contra bad
  have low (v : V) (hv : v ∈ A ∪ B) :
      1 + (if v ∈ A ∩ B then 1 else 0) ≤ ∑ e ∈ H, if v ∈ sites e then 1 else (0 : ℕ) := by
    obtain ⟨e, he, hev⟩ := used v hv
    have pos : 0 < (H.filter (fun i => v ∈ sites i)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hev⟩⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    split
    · rename_i hab
      have ne : (H.filter (fun i => v ∈ sites i)).card ≠ 1 :=
        fun eq => bad ⟨v,hab,eq⟩
      omega
    · omega
  have high (e : E) (he : e ∈ H) :
      (∑ v ∈ A ∪ B, if v ∈ sites e then 1 else (0 : ℕ)) ≤ 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ← ternary e he]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  have both : (A ∪ B).filter (fun v => v ∈ A ∩ B) = A ∩ B := by
    ext v
    simp only [mem_filter,mem_union,mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl h.1,h⟩⟩
  have q := sum_le_sum low
  rw [sum_comm (s := A ∪ B) (t := H)] at q
  have r := le_trans q (sum_le_sum high)
  rw [sum_add_distrib, ← sum_filter, both] at r
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at r
  rw [card_union_add_card_inter] at r
  omega

#print axioms private_both
end TwoPrimeClosureSupports
