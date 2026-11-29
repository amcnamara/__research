import Std.Tactic

namespace OpaqueBernoulliTilts

/-- Two symmetric Bernoulli models under a common positive odds tilt have their
largest separation at unit tilt. These are the cleared denominator factors. -/
private theorem orderedIdentity (a b u k : Nat) :
    (a*u + b*(u+k)) * (b*u + a*(u+k)) =
      (a+b)*(a+b)*u*(u+k) + a*b*k*k := by
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

private theorem orderedBound (a b u k : Nat) :
    (a+b)*(a+b)*u*(u+k) ≤ (a*u + b*(u+k)) * (b*u + a*(u+k)) := by
  rw [orderedIdentity]
  omega

theorem tiltDenominator (a b u v : Nat) :
    (a+b)*(a+b)*u*v ≤ (a*u+b*v)*(b*u+a*v) := by
  rcases Nat.le_total u v with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact orderedBound a b u k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
      using orderedBound a b v k

#print axioms tiltDenominator

end OpaqueBernoulliTilts
