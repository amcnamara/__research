import Std

namespace MaskedMultiplierBudget

/-- Counts of an output event on A, B, and A∩B, given a common
denominator. A and B are the two zero-polynomial events. -/
theorem replaceBoth (n x y xy a b ab den num : Nat)
    (left : x * den = a * num) (right : y * den = b * num)
    (both : xy * den = ab * num)
    (union : n + xy = x+y) (mass : Nat) (total : mass+ab = a+b) :
    n * den = mass * num := by
  have h1 := congrArg (fun t => t * den) union
  have h2 := congrArg (fun t => t * num) total
  simp only [Nat.add_mul] at h1 h2
  omega

/-- The new cycle divides into complete old cycles. A remaining
partial new cycle occupies less than 2^(-92N/100) of the old tape. -/
theorem lastTail (K D m R Q b bits : Nat) (bpos : 0 < b) (qpos : 0 < R*Q)
    (tape : b*2^(D*m) ≤ 2^bits)
    (order : R*Q ≤ 2^(8*m)) (bound : 100*K ≤ D) :
    let cycle := b*(R*Q)^K
    cycle ≤ 2^bits ∧ (2^bits % cycle)*2^(92*(D*m)/100) < 2^bits := by
  intro cycle
  have h0 := Nat.mul_le_mul_right m bound
  rw [Nat.mul_assoc] at h0
  have h1 : (8*m)*K+92*(D*m)/100 ≤ D*m := by
    rw [Nat.mul_assoc, Nat.mul_comm m K]
    omega
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) h1
  have h3 := Nat.pow_le_pow_left order K
  have h4 : cycle * 2^(92*(D*m)/100) ≤ 2^bits := by
    unfold cycle
    rw [Nat.mul_assoc]
    apply Nat.le_trans _ tape
    apply Nat.mul_le_mul_left
    rw [Nat.pow_add] at h2
    rw [Nat.pow_mul] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right _ h3) h2
  have h5 : 0 < 2^(92*(D*m)/100) := Nat.pow_pos (by decide)
  constructor
  · exact Nat.le_trans (Nat.le_mul_of_pos_right _ h5) h4
  · have h : 0 < cycle := Nat.mul_pos bpos (Nat.pow_pos qpos)
    exact Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ h) h5) h4

/-- Exponent slack so the sum of the moment errors in each
column is at most one quarter. -/
theorem reweightSlack (r D s t : Nat)
    (size : D ≤ 256*r) (large : 3960 ≤ s) (pos : 0 < r) (frac : 4*t ≤ r) :
    2*D+3+3*t*s ≤ r*s := by
  have h1 := Nat.mul_le_mul_right s frac
  have h2 := Nat.mul_le_mul_left r large
  rw [Nat.mul_assoc] at h1
  rw [Nat.mul_comm r 3960] at h2
  rw [Nat.mul_assoc]
  omega

/-- Block availability in all three versions of the sampling bound. -/
theorem activeSupply (D t : Nat) (hD : 256 ≤ D)
    (budget : 1000*t < 458*D + 1000) :
    25600*t ≤ (127*100-256)*D := by omega

#print axioms replaceBoth
#print axioms lastTail
#print axioms reweightSlack
#print axioms activeSupply

end MaskedMultiplierBudget
