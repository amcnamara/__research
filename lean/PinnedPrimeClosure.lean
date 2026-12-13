import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Action.Basic

namespace PinnedPrimeClosure
open Finset

/-- Count fresh incidences in a candidate difference of two closures. -/
theorem private_site {V E : Type} [DecidableEq V] (H : Finset E)
    (fresh : Finset V) (sites : E → Finset V)
    (ternary : ∀ e ∈ H, (sites e).card = 3)
    (used : ∀ v ∈ fresh, ∃ e ∈ H, v ∈ sites e)
    (growth : 3 * H.card < 2 * fresh.card) :
    ∃ v ∈ fresh, (H.filter (fun e => v ∈ sites e)).card = 1 := by
  by_contra h
  have low (v : V) (hv : v ∈ fresh) :
      2 ≤ ∑ e ∈ H, if v ∈ sites e then 1 else (0 : ℕ) := by
    obtain ⟨e, he, hev⟩ := used v hv
    have pos : 0 < (H.filter (fun i => v ∈ sites i)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hev⟩⟩
    have ne : (H.filter (fun i => v ∈ sites i)).card ≠ 1 := fun eq => h ⟨v,hv,eq⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega
  have high (e : E) (he : e ∈ H) :
      (∑ v ∈ fresh, if v ∈ sites e then 1 else (0 : ℕ)) ≤ 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ← ternary e he]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  have q := sum_le_sum low
  rw [sum_comm (s := fresh) (t := H)] at q
  have r := le_trans q (sum_le_sum high)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at r
  omega

/-- Pair marginals eliminate an unused site in a signed product weight. -/
theorem integrate {D R : Type} [Fintype D] [CommRing R]
    (wx : D → R) (wy wz : R) (q : D → R)
    (unit_x : ∀ x, wx x * wx x = 1)
    (unit_y : wy * wy = 1) (unit_z : wz * wz = 1)
    (pair : ∑ x, q x = wy * wz) :
    (∑ x, wx x * (q x * wx x * wy * wz)) = 1 := by
  have eq (x : D) : wx x * (q x * wx x * wy * wz) = q x * wy * wz := by
    rw [← mul_assoc, ← mul_assoc, mul_left_comm, unit_x, mul_one]
  simp_rw [eq]
  rw [← sum_mul, ← sum_mul, pair, mul_assoc, mul_mul_mul_comm, unit_z, mul_one, unit_y]

#print axioms private_site
#print axioms integrate
end PinnedPrimeClosure
