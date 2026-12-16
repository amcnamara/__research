import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharedSlots

/-- For each of the two first gates per regular input, count its uses
outside those first gates, its selected children, and the units it receives.
The exception is measured explicitly, without an assumption of a tree. -/
structure Account where
  slots : ℕ
  send : ℕ
  mate : ℕ
  self : ℕ
  error : ℕ
  distinct : mate ≤ slots
  once : self ≤ 1
  own : self ≠ 0 → 2 ≤ slots
  noUse : slots = 0 → 2 ≤ send + error
  sole : slots = 1 → mate ≤ send + error
  twice : slots = 2 → self ≠ 0 → mate ≤ 1 + error

def received (u : Account) := u.mate + u.self

theorem local_charge (u : Account) :
    received u + 2 ≤ 2 * u.slots + u.send + u.error := by
  unfold received
  have := u.distinct
  have := u.once
  have := u.own
  have := u.noUse
  have := u.sole
  have := u.twice
  omega

variable {I : Type*} [Fintype I]

/-- The unused slots include actual sibling inputs used for a charge.
The single final output may require one extra drop. -/
theorem available (u : I → Account) (core unused dropped : ℕ)
    (supply : (∑ i, (u i).slots) + unused ≤ 2 * core + 1)
    (demand : (∑ i, (u i).send) ≤ (∑ i, received (u i)) + unused + dropped) :
    2 * Fintype.card I + unused ≤ 4 * core + 2 + dropped + ∑ i, (u i).error := by
  have both := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_charge (u i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Nat.cast_id, ← Finset.mul_sum] at both
  omega

/-- The remaining core counts both gate types and all wiring reuse. The
input error includes reserved permissions and exceptional labels. -/
theorem original_size (u : I → Account) (core unused dropped : ℕ)
    (supply : (∑ i, (u i).slots) + unused ≤ 2 * core + 1)
    (demand : (∑ i, (u i).send) ≤ (∑ i, received (u i)) + unused + dropped)
    {n size removed regular omitted : ℕ}
    (names : Fintype.card I = 2 * regular)
    (inputs : n ≤ removed + regular + omitted)
    (paid : 3 * removed + 2 * regular + core ≤ size) :
    12 * n ≤ 4 * size + 12 * omitted + 2 + dropped + ∑ i, (u i).error := by
  have := available u core unused dropped supply demand
  omega

#print axioms local_charge
#print axioms available
#print axioms original_size

end SharedSlots
