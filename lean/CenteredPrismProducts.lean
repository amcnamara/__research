import Std

namespace CenteredPrismProducts

private theorem next_cube (d : Nat) (h : 4 ≤ d) :
    (d+1)^3 * 4 ≤ d^3 * 9 := by
  have h' := Nat.pow_le_pow_left (show 4 * (d+1) ≤ 5 * d by omega) 3
  rw [Nat.mul_pow, Nat.mul_pow] at h'
  omega

/-- Cleared square of the local influence estimate after charging at most 2d children. -/
theorem contraction_square (d : Nat) (positive : 1 ≤ d) :
    d^3 * 4^(d-1) ≤ 8 * 9^(d-1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd : 4 ≤ d
    · have hs : d = d-1+1 := by omega
      have e4 : 4^d = 4^(d-1) * 4 := by
        conv => lhs; arg 2; rw [hs]
        exact Nat.pow_succ _ _
      have e9 : 9^d = 9^(d-1) * 9 := by
        conv => lhs; arg 2; rw [hs]
        exact Nat.pow_succ _ _
      simp only [Nat.succ_sub_one, e4, e9]
      calc
        _ = (d+1)^3 * 4 * 4^(d-1) := by ac_rfl
        _ ≤ d^3 * 9 * 4^(d-1) := Nat.mul_le_mul_right _ (next_cube d hd)
        _ = d^3 * 4^(d-1) * 9 := by ac_rfl
        _ ≤ 8 * 9^(d-1) * 9 := Nat.mul_le_mul_right _ (ih (by omega))
        _ = _ := by ac_rfl
    · have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases cases with h|h|h|h <;> subst d <;> decide

/-- If the recursion charges B levels to d incident edges then 2^B times
the squared influence bound is at most one. -/
theorem branch_truncation (d B : Nat) (positive : 1 ≤ d) (cost : 2^B ≤ 2*d) :
    2^B * (d^2 * 4^(d-1)) ≤ 16 * 9^(d-1) := by
  calc
    _ ≤ 2*d * (d^2 * 4^(d-1)) := Nat.mul_le_mul_right _ cost
    _ = 2 * (d^3 * 4^(d-1)) := by rw [Nat.pow_succ d 2]; ac_rfl
    _ ≤ 2 * (8 * 9^(d-1)) := Nat.mul_le_mul_left _ (contraction_square d positive)
    _ = _ := by rw [←Nat.mul_assoc]

#print axioms contraction_square
#print axioms branch_truncation

end CenteredPrismProducts
