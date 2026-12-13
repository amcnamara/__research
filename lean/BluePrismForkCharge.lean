import SixUsePrismDeficit
import SerialPrismPoolMoves

namespace BluePrismForkCharge

open Finset SixUsePrismDeficit SerialPrismPoolMoves
variable {ι : Type*} [DecidableEq ι]

/-- A power comparison with no logarithm or floating-point estimate. -/
theorem price {u i r : ℕ} (count : 7^u ≤ i^6) (room : 5*r ≤ 2*u+4) :
    2^(r+1) ≤ 4*i := by
  have h : (2^(r+1))^30 ≤ (4*i)^30 := by
    calc
      (2^(r+1))^30 = 2^((r+1)*30) := (pow_mul ..).symm
      _ ≤ 2^(60+12*u) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^30*(2^12)^u := by rw [pow_add, pow_mul,show 2^60=(4:ℕ)^30 by decide]
      _ ≤ 4^30*(7^5)^u :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2^12 ≤ 7^5) u)
      _ = 4^30*(7^u)^5 := by rw [← pow_mul,mul_comm 5, pow_mul]
      _ ≤ 4^30*(i^6)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count 5)
      _ = (4*i)^30 := by rw [mul_pow,← pow_mul]
  refine le_of_not_gt ?_
  intro smaller
  exact (Nat.not_lt.mpr h) (Nat.pow_lt_pow_left smaller (by decide))

/-- The sorted contacts can exclude two first sites. The lock gives
four copies of every independent set of the remaining switches. -/
theorem budget (first candidate good : Finset ι) (socket closed : ι → Finset ι)
    (a l b m : ℕ) (forks : 4*b ≤ a)
    (route : 4*l+5*a ≤ 4*good.card)
    (starts : first.card ≤ 2)
    (incoming : good ⊆ (first ∪ candidate).biUnion socket)
    (two : ∀ i ∈ first ∪ candidate, (socket i).card ≤ 2)
    (self : ∀ x ∈ candidate, x ∈ closed x)
    (sym : ∀ x ∈ candidate, ∀ y ∈ candidate, x ∈ closed y → y ∈ closed x)
    (deg : ∀ x ∈ candidate, (closed x).card ≤ 5)
    (lift : 4*(moves closed candidate).card ≤ m) :
    2^(b+l/5+1) ≤ m := by
  have x := capacity _ _ _ _ incoming two
  have y := card_union_le first candidate
  have cnt := copies closed candidate self sym (fun i hi => (deg i hi).trans (by decide))
  exact (price cnt (by omega : 5*(b+l/5) ≤ 2*candidate.card+4)).trans lift

/-- The first group may be credited before the first lookup. -/
theorem debit (advance weight : ℕ) (paid : advance ≤ weight) :
    (1/((3+advance : ℕ):ℚ)) * (1 - ((weight-advance:ℕ):ℚ)/
        ((3+weight:ℕ):ℚ)) = 1/((3+weight:ℕ):ℚ) := by
  have h := survival (3+advance) (weight-advance) (by omega)
  rw [← Nat.cast_add, show 3+advance+(weight-advance) = 3+weight by omega] at h
  exact h

#print axioms price
#print axioms budget
#print axioms debit
end BluePrismForkCharge
