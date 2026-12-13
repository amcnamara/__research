import OnePrismTriangle

namespace PassivePrismStar

-- Center is an independent bit outside the boundary. When the path is full
-- it must be vacant. The first position is active only at full length.
theorem readout (clear : Nat → Prop) (vac : clear 0) (a b c x y z t : Nat)
    (center : clear 6 → t = 0) (allowed : t ≤ 1)
    (valid : OnePrismTriangle.ok 6 4 clear a b c x y z) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ x = 6 ∧ y = 0 ∧ z ≤ 4 ∧ t = 0 ∧ clear 6) := by
  have h := (OnePrismTriangle.modes (by decide : 0 < 6) (by decide : 0 < 4)
    clear vac a b c x y z).mp valid
  rcases h with off|on
  · omega
  · exact .inr (.inr ⟨on.1, on.2.1, on.2.2.1, on.2.2.2.1, on.2.2.2.2.1,
       on.2.2.2.2.2.1, center on.2.2.2.2.2.2, on.2.2.2.2.2.2⟩)

def ones (d z : Nat) := 320*d^5 + z^5
def total (d z : Nat) := 320*d^5 + 65*z^5

-- d counts root-vacant selections and z counts all selections.
theorem lowOdds (d z : Nat) (hd : 0 < d) (h : 200*z ≤ 213*d) :
    7856*total d z < 10000*ones d z := by
  have bound := Nat.pow_le_pow_left h 5
  rw [Nat.mul_pow, Nat.mul_pow] at bound
  have pos : 0 < d^5 := Nat.pow_pos hd
  unfold total ones
  omega

theorem highOdds (d z : Nat) (hd : 0 < d) (h : 173*d ≤ 100*z) :
    10000*ones d z < 2528*total d z := by
  have bound := Nat.pow_le_pow_left h 5
  rw [Nat.mul_pow, Nat.mul_pow] at bound
  have pos : 0 < d^5 := Nat.pow_pos hd
  unfold total ones
  omega

-- 2503/10000 pays for the quarter sampler and heat. The comparison
-- threshold is 5200/10000. Integers use a common denominator.
theorem robust (n d m : Nat)
    (allow : 10000*n ≤ 10000*m + 2503*d ∧ 10000*m ≤ 10000*n + 2503*d) :
    (10000*n > 7856*d → 10000*m > 5350*d) ∧
    (10000*n < 2528*d → 10000*m < 5050*d) := by omega

#print axioms readout
#print axioms lowOdds
#print axioms highOdds
#print axioms robust
end PassivePrismStar
