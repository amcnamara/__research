import Std.Tactic

namespace ColdIncidentVotes

/-- Each entry holds the shared integer count and one less than the positive difference
in losses across a named-site flip. Clear common denominators at the selected weight. -/
def side (base : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (c, k) :: xs => c * base^(k+1) + side base xs

private theorem termRatio (p q c k : Nat) (h : p ≤ q) :
    q * (c * p^(k+1)) ≤ p * (c * q^(k+1)) := by
  have powers : p^k ≤ q^k := Nat.pow_le_pow_left h k
  have longer := Nat.mul_le_mul_left (p*q*c) powers
  simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using longer

theorem sideRatio (p q : Nat) (h : p ≤ q) (xs : List (Nat × Nat)) :
    q * side p xs ≤ p * side q xs := by
  induction xs with
  | nil => simp [side]
  | cons head tail ih =>
    obtain ⟨c, k⟩ := head
    simpa only [side, Nat.mul_add] using Nat.add_le_add (termRatio p q c k h) ih

/-- With an arbitrary tied mass, the probability of a strictly improving proposed flip
is at most p/(p+q). This statement is written with no divisions. -/
theorem improvingCap (p q ties : Nat) (h : p ≤ q) (xs : List (Nat × Nat)) :
    (p+q) * side p xs ≤ p * (side p xs + side q xs + ties) := by
  have bound := sideRatio p q h xs
  simp only [Nat.add_mul, Nat.mul_add]
  omega

#print axioms sideRatio
#print axioms improvingCap

end ColdIncidentVotes
