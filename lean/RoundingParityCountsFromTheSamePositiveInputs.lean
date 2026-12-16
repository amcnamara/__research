import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Monotone.Basic

namespace UpwardParity

/-- The least count above (or equal to) a proposed nonroot count that
with root one attains the given parity. -/
def up (p w : ℕ) : ℕ := if (w + 1) % 2 = p then w else w + 1

theorem increasing (p : ℕ) : Monotone (up p) := by
  intro x y h
  by_cases e : x = y
  · exact e ▸ le_rfl
  simp only [up]
  split_ifs <;> omega

variable {ι : Type*}

/-- There may be repeated recovery sets. The load and leftover account for
each nonroot input exactly load times. The bucket endpoint is a strict
upper bound on the original weight. -/
theorem invert (sets : Finset ι) (cnt parity : ι → ℕ)
    (load rem bit total low width : ℕ) (pos : 0 < load)
    (hb : bit ≤ 1)
    (syndrome : ∀ i ∈ sets, parity i = (cnt i + bit) % 2)
    (parts : load * total = rem + (∑ i ∈ sets, cnt i) + load * bit)
    (capacity : load * width ≤ load + sets.card)
    (lo : low ≤ total) (hi : total < low + width) :
    load * (low + width) ≤ rem + (∑ i ∈ sets, up (parity i) (cnt i)) + load ↔ bit = 0 := by
  have coins : ∀ i ∈ sets, up (parity i) (cnt i) = cnt i + (1 - bit) := by
    intro i h
    rw [syndrome i h]
    simp only [up]
    split <;> omega
  rw [Finset.sum_congr rfl coins, Finset.sum_add_distrib]
  rcases Nat.eq_zero_or_pos bit with h | h
  · have le := Nat.mul_le_mul_left load lo
    simp [h] at parts ⊢
    rw [Nat.mul_add]
    omega
  · have e : bit = 1 := by omega
    have lt := Nat.mul_lt_mul_of_pos_left hi pos
    simp [e] at parts ⊢
    omega

#print axioms increasing
#print axioms invert

end UpwardParity
