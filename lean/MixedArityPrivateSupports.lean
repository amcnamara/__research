import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MixedArityPrivateSupports
open Finset

/-- Extend TwoPrimeClosureSupports.private_both to row-dependent quotas.
A singleton in the intersection is counted twice, charging its extra unit
to the unique row containing it. -/
theorem meetQuota {V E : Type} [DecidableEq V] (H : Finset E)
    (A B : Finset V) (sites : E → Finset V) (q : E → ℕ)
    (used : ∀ v ∈ A ∪ B, ∃ e ∈ H, v ∈ sites e)
    (growth : (∑ e ∈ H, ((sites e).card + (q e - 1))) < A.card + B.card) :
    ∃ e ∈ H, q e ≤ ((sites e).filter (fun v =>
      v ∈ A ∩ B ∧ (H.filter (fun i => v ∈ sites i)).card = 1)).card := by
  by_contra bad
  let degree := fun v => (H.filter (fun i => v ∈ sites i)).card
  let single := fun v => v ∈ A ∩ B ∧ degree v = 1
  let cnt := fun v e => (if v ∈ sites e then 1 else (0 : ℕ)) +
                          (if v ∈ sites e ∧ single v then 1 else 0)
  have low (v : V) (hv : v ∈ A ∪ B) :
      1 + (if v ∈ A ∩ B then 1 else 0) ≤ ∑ e ∈ H, cnt v e := by
    obtain ⟨e, he, hev⟩ := used v hv
    have pos : 0 < degree v := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hev⟩⟩
    dsimp only [cnt]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    change 1 + _ ≤ degree v + _
    split
    · rename_i hab
      by_cases h : degree v = 1
      · have pos' : 0 < (H.filter (fun i => v ∈ sites i ∧ single v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hev, hab, h⟩⟩
        omega
      · omega
    · omega
  have high (e : E) (he : e ∈ H) :
      (∑ v ∈ A ∪ B, cnt v e) ≤ (sites e).card + (q e - 1) := by
    dsimp only [cnt]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    apply Nat.add_le_add (card_le_card fun v hv => (mem_filter.mp hv).2)
    have lim : ((sites e).filter single).card < q e :=
      Nat.lt_of_not_ge fun h => bad ⟨e, he, h⟩
    apply le_trans _ (show ((sites e).filter single).card ≤ q e - 1 by omega)
    exact card_le_card fun v hv => mem_filter.mpr (mem_filter.mp hv).2
  have both : (A ∪ B).filter (fun v => v ∈ A ∩ B) = A ∩ B := by
    ext v
    simp only [mem_filter, mem_union, mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl h.1,h⟩⟩
  have z := sum_le_sum low
  rw [sum_comm (s := A ∪ B) (t := H)] at z
  have r := le_trans z (sum_le_sum high)
  rw [sum_add_distrib, ← sum_filter, both] at r
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at r
  rw [card_union_add_card_inter] at r
  exact Nat.not_lt_of_ge r growth

/-- Count in units of eight. The mixed expansion assigns one eighth
    of the budgeted weight to every row beyond the closure charge. -/
theorem slack (old blocks rb slots v : ℕ)
    (r : 2 * blocks ≤ rb)
    (wide : 14 * old + 8 * slots < 8 * v + 8 * blocks + rb) :
    12 * old + 8 * slots + (old + rb) < 8 * v + 4 * rb + 4 * blocks := by
  omega

#print axioms meetQuota
#print axioms slack
end MixedArityPrivateSupports
