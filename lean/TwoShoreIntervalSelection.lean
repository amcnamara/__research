import Std

namespace TwoShoreIntervalSelection

/-- Clearing a common denominator of the shore totals, if the upper endpoint of a
fair prefix is below the lower mass estimate, every completion chooses the first shore. -/
theorem first_prefix (x y a d j H : Nat) (bound : j+1 ≤ H)
    (lo : a ≤ x) (hi : y ≤ d)
    (test : (j+1)*(a+d) ≤ H*a) : (j+1)*(x+y) ≤ H*x := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le bound
  rw [hr,Nat.add_mul (j+1) r,Nat.mul_add (j+1)] at test ⊢
  have h := Nat.le_of_add_le_add_left test
  exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ hi)
    (Nat.le_trans h (Nat.mul_le_mul_left _ lo))) _

/-- At equality of real thresholds the convention assigns the second shore. -/
theorem second_prefix (x y b c j H : Nat) (bound : j ≤ H)
    (hi : x ≤ b) (lo : c ≤ y)
    (test : H*b ≤ j*(b+c)) : H*x ≤ j*(x+y) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le bound
  rw [hr,Nat.add_mul,Nat.mul_add] at test ⊢
  have h := Nat.le_of_add_le_add_left test
  exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ hi)
    (Nat.le_trans h (Nat.mul_le_mul_left _ lo))) _

/-- Change a single factor from 1+l/T to 1+(l+w)/T, all other factors fixed.
The cleared numerator of the change in normalized mass is K*D*w.
The second bound shows that the probability changes by at most w/T. -/
theorem single_factor (K D T l w : Nat) :
    K*(T+l+w)*(K*(T+l)+D) =
      K*(T+l)*(K*(T+l+w)+D) + K*D*w ∧
    K*D*T ≤ (K*(T+l)+D)*(K*(T+l+w)+D) := by
  constructor
  · rw [Nat.mul_add (K*(T+l+w)), Nat.mul_add (K*(T+l)),
        Nat.mul_comm (K*(T+l+w)) (K*(T+l))]
    rw [Nat.mul_add K (T+l) w, Nat.add_mul]
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]
  · calc
      _ = (K*T)*D := by ac_rfl
      _ ≤ (K*(T+l)+D)*(K*(T+l+w)+D) := Nat.mul_le_mul
        (Nat.le_trans (Nat.mul_le_mul_left K (Nat.le_add_right T l)) (Nat.le_add_right _ D))
        (by omega)

#print axioms first_prefix
#print axioms second_prefix
#print axioms single_factor
end TwoShoreIntervalSelection
