import Std.Tactic

/-! Multiplicity interpolation at scale q for a centered rational score.
w = L-1. The last argument of margin follows from 4 q rho^2 ≥ L
and d+1 ≥ q(q rho−2) for the strict integral degree in the reader. -/
namespace PublicScoreRoom

private theorem gap (q d : Nat) (big : 128 ≤ q)
    (small : 256*(d*d)+64*(q*(q*q)) ≤ q*q*(q*q)) :
    16*d+32*q < q*q := by
  have hq := Nat.mul_le_mul_right q big
  by_cases ok : 16*d+32*q < q*q
  · exact ok
  have t : q*q-32*q ≤ 16*d := by omega
  have h := Nat.mul_le_mul t t
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub] at h
  have e1 : q*q*(32*q) = 32*(q*(q*q)) := by ac_rfl
  have e2 : 32*q*(q*q) = 32*(q*(q*q)) := by ac_rfl
  have e3 : 32*q*(32*q) = 1024*(q*q) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm q, ← Nat.mul_assoc]
  have e4 : 16*d*(16*d) = 256*(d*d) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm d, ← Nat.mul_assoc]
  rw [e1,e2,e3,e4] at h
  have e := Nat.mul_le_mul_right (q*q) big
  omega

theorem margin (q w d : Nat) (pos : 0 < w) (rate : 64*(w+1) ≤ q)
    (round : (w+1)*(q*(q*q)) ≤ 4*((d+(2*q+1))*(d+(2*q+1)))) :
    w*(q*(q*q)) < 4*(d*d) := by
  have size : 128 ≤ q := by omega
  have hq := Nat.mul_le_mul_right q size
  by_cases yes : w*(q*(q*q)) < 4*(d*d)
  · exact yes
  have ht := Nat.mul_le_mul_right (q*(q*q)) rate
  rw [Nat.mul_assoc 64, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc q q (q*q)] at ht
  have b := gap q d size (by omega)
  have b' := Nat.mul_le_mul_right q (Nat.le_of_lt b)
  rw [Nat.add_mul, Nat.mul_assoc 16, Nat.mul_assoc 32, Nat.mul_assoc q] at b'
  rw [Nat.add_mul _ 1, Nat.one_mul] at round
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
             Nat.mul_assoc, Nat.mul_left_comm d 2, Nat.mul_left_comm q 2,
             Nat.mul_comm q d] at round
  omega

/-- Enough monomials under the Parseval charge for scores in [0,1]. -/
theorem room (q w d h count cost : Nat) (pos : 0 < w) (rate : 64*(w+1) ≤ q)
    (round : (w+1)*(q*(q*q)) ≤ 4*((d+(2*q+1))*(d+(2*q+1))))
    (charge : 8*cost ≤ q*(q*q))
    (lo : w*h ≤ d) (hi : d < w*(h+1))
    (counted : 2*count = (h+1)*(2*d+2-w*h)) : cost < count := by
  have price := margin q w d pos rate round
  have lower : d*d < w*(2*count) := by
    rw [counted, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt hi))
      (Nat.mul_lt_mul_of_pos_left (show d < 2*d+2-w*h by omega) (by omega))
  have upper := Nat.mul_le_mul_left w charge
  rw [Nat.mul_left_comm w 2] at lower
  rw [Nat.mul_left_comm w 8] at upper
  exact Nat.lt_of_mul_lt_mul_left (a:=w) (by omega)

#print axioms margin
#print axioms room
end PublicScoreRoom
