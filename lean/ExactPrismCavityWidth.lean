import Std

namespace ExactPrismCavityWidth

/-- At least six incidences. Replacing a 2/3 endpoint by a 1/2 endpoint
cannot increase this product influence bound. -/
theorem highEndpoints (d j : Nat) (hd : 6 ≤ d) :
    3^j * (d + 2*j) ≤ 4^j * d := by
  induction j with
  | zero => simp
  | succ j ih =>
    have localStep : 3 * (d + 2*(j+1)) ≤ 4 * (d + 2*j) := by omega
    calc
      _ = 3^j * (3 * (d + 2*(j+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 3^j * (4 * (d + 2*j)) := Nat.mul_le_mul_left _ localStep
      _ = 4 * (3^j * (d + 2*j)) := by ac_rfl
      _ ≤ 4 * (4^j * d) := Nat.mul_le_mul_left _ ih
      _ = 4^(j+1) * d := by rw [Nat.pow_succ]; ac_rfl

/-- The desired upper bound after replacing 2^B by 2d and B by d
in the remaining (201/200)^B factor. -/
theorem largeBranch (d : Nat) (hd : 7 ≤ d) :
    1000 * (d^2 * 67^d) ≤ 999 * (3 * 100^d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => decide
  | succ k ih =>
    specialize ih (by omega)
    let m := 7 + k
    have inc : (m+1)^2 * 67 ≤ m^2 * 100 := by
      have h := Nat.pow_le_pow_left (show 7 * (m+1) ≤ 8 * m by dsimp [m]; omega) 2
      rw [Nat.mul_pow, Nat.mul_pow] at h
      omega
    change 1000 * ((m+1)^2 * 67^(m+1)) ≤ 999 * (3 * 100^(m+1))
    calc
      _ = (1000 * ((m+1)^2 * 67)) * 67^m := by rw [Nat.pow_succ 67]; ac_rfl
      _ ≤ (1000 * (m^2 * 100)) * 67^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ inc)
      _ = 1000 * (m^2 * 67^m) * 100 := by ac_rfl
      _ ≤ 999 * (3 * 100^m) * 100 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ 100]; ac_rfl

def smallCost (d : Nat) : Nat := if d ≤ 2 then 1 else if d ≤ 4 then 2 else 3

/-- All endpoint patterns in degrees one through six. The j half endpoints
have derivative 1/4, the other endpoints 1/9. -/
theorem smallBranch : ∀ d j : Fin 7, 1 ≤ d.val → j.val ≤ d.val →
    1000 * 201^(smallCost d.val) * 2^d.val * 3^j.val * (d.val + 2*j.val) ≤
    999 * 100^(smallCost d.val) * 3^d.val * 4^j.val * 6 := by decide

#print axioms highEndpoints
#print axioms largeBranch
#print axioms smallBranch

end ExactPrismCavityWidth
