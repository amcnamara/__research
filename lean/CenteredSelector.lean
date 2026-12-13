import Std.Tactic

/-! Integer interpolation budgets for the centered scalar test.
The scale in this file is 2048*q. M is mass*(q*q-mass). -/

namespace CenteredSelector

private theorem crossAux (a b : Nat) (h : a ≤ b) :
    a*b + a*b ≤ a*a + b*b := by
  have u := Nat.mul_le_mul_left a h
  have v := Nat.mul_le_mul_left b h
  have t := Nat.mul_le_mul_right (b-a) h
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm b a] at t
  rw [Nat.mul_comm b a] at v
  omega

private theorem cross (a b : Nat) : a*b + a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h
  · exact crossAux a b h
  · rw [Nat.mul_comm a b, Nat.add_comm (a*a)]
    exact crossAux b a h

/-- Any nonconstant fiber has this lower bound, including singleton support. -/
theorem variance (q m : Nat) (pos : 0 < m) (small : m < q*q) :
    q*q ≤ m*(q*q-m)+1 := by
  have h := Nat.mul_le_mul_left (m-1) (show 1 ≤ q*q-m by omega)
  rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at h
  have extra := Nat.mul_le_mul_right (q*q-m) (show 1 ≤ m by omega)
  rw [Nat.one_mul] at extra
  omega

/-- The first integer above the strict rounded degree suffices as input.
This need only be used if the earlier interpolation charges have failed. -/
theorem margin (q M d : Nat) (size : 128 ≤ q) (mass : q*q ≤ M+1)
    (round : 16647192576*M ≤ 250000*((d+(2*q+1))*(d+(2*q+1)))) :
    65536*M < d*d := by
  let e := 2*q+1
  have small : 32*(e*e) ≤ 130*M := by
    have big := Nat.mul_le_mul_right q size
    dsimp [e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
               Nat.mul_assoc, Nat.mul_left_comm q 2]
    omega
  have t := cross d (128*e)
  rw [Nat.mul_left_comm d, Nat.mul_assoc 128 e, Nat.mul_left_comm e] at t
  have square : (d+e)*(d+e) = d*d+(d*e+d*e)+e*e := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm e d]
    omega
  change 16647192576*M ≤ 250000*((d+e)*(d+e)) at round
  have h : 128*((d+e)*(d+e)) ≤ 129*(d*d)+16512*(e*e) := by
    rw [square]
    omega
  have h' : 128*((d+e)*(d+e)) ≤ 129*(d*d)+67080*M := by omega
  have hp : 0 < M := by
    have big := Nat.mul_le_mul size size
    omega
  have h'' : 16647192576*128*M ≤ 250000*(129*(d*d)+67080*M) := by
    omega
  omega

/-- Compare the number of derivative conditions with the exact weighted
monomial count. The charge premise follows from Parseval and rounding. -/
theorem room (q M d w h count cost : Nat)
    (rate : 64*w ≤ q)
    (lo : w*h ≤ d) (hi : d < w*(h+1))
    (formula : 2*count = (h+1)*(2*d+2-w*h))
    (charge : q*cost ≤ 2097152*M)
    (enough : 65536*M < d*d) : cost < count := by
  have step : d*d < w*(2*count) := by
    rw [formula, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt hi))
      (Nat.mul_lt_mul_of_pos_left (show d < 2*d+2-w*h by omega) (by omega))
  rw [Nat.mul_left_comm w 2] at step
  have hc := Nat.mul_le_mul_right cost rate
  rw [Nat.mul_assoc] at hc
  exact Nat.lt_of_mul_lt_mul_left (a:=w) (by omega)

#print axioms variance
#print axioms margin
#print axioms room

end CenteredSelector
