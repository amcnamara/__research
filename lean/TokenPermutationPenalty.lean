import Std

namespace TokenPermutationPenalty

private theorem tangent (d s : Nat) : s*d + s*d ≤ s*s + d*d := by
  rcases Nat.le_total d s with lo | lo
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le lo
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm z d]
    omega
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le lo
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm z s]
    omega

/-- One common charge for both the pre-repair deviation and all lost slots.
    Scale d, s and M by k to clear the fractional column mean. -/
theorem afterRepair (d s M H : Nat) (pos : 0 < s)
    (potential : d*d + 4*s*M*H ≤ s*s + 4*s*M) :
    d + 2*M*H ≤ s + 2*M := by
  have tan := tangent d s
  have aux : s * (d + 2*M*H) ≤ s * (s + 2*M) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s 2]
    have regroup : 4*s*M*H = 4*(s*M*H) := by simp [Nat.mul_assoc]
    have regroup' : 4*s*M = 4*(s*M) := by simp [Nat.mul_assoc]
    rw [regroup,regroup'] at potential
    have two : 2*s*M*H = 2*(s*M*H) := by simp [Nat.mul_assoc]
    have two' : 2*s*M = 2*(s*M) := by simp [Nat.mul_assoc]
    rw [two,two']
    omega
  exact Nat.le_of_mul_le_mul_left aux pos

theorem vacancy (k B D s M row col : Nat)
    (check : B + D + s + 2*M + 3 ≤ k)
    (heaviest : col ≤ 1 + D + s + 2*M) (lightest : k ≤ row + B + 2) :
    col ≤ row := by omega

#print axioms afterRepair
#print axioms vacancy
end TokenPermutationPenalty
