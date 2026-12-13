import Std

namespace SerialPoolTransfer

/-- Numbers ending with the second P site ordinary and switched, respectively.
    Only the first occurrence is fixed within each binary clause. -/
def counts : Nat → Nat × Nat
  | 0 => (1, 0)
  | k + 1 =>
    let (v, w) := counts k
    (6*v + 3*w, v + w)

def mass (k : Nat) : Nat := (counts k).1 + (counts k).2

theorem reserve (k : Nat) : 5 * (counts k).2 ≤ (counts k).1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [counts]
    omega

theorem step (k : Nat) : 13 * mass k ≤ 2 * mass (k+1) := by
  have h := reserve k
  simp only [mass, counts]
  omega

theorem growth (k : Nat) : 13^k ≤ 2^k * mass k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      _ = 13 * 13^k := Nat.pow_succ'
      _ ≤ 13 * (2^k * mass k) := Nat.mul_le_mul_left _ ih
      _ = 2^k * (13 * mass k) := Nat.mul_left_comm _ _ _
      _ ≤ 2^k * (2 * mass (k+1)) := Nat.mul_le_mul_left _ (step k)
      _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_succ]

/-- r includes the erased coordinates, desired precision and one spare bit.
    Statement conditional on the boundary maps to and from the real words. -/
theorem gain {k r : Nat} (budget : 10*r ≤ 7*k) : 2^r * 4^k ≤ mass k := by
  have bound : (2^r * 8^k)^10 ≤ (13^k)^10 := by
    calc
      _ = 2^(10*r) * (8^10)^k := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r, ← Nat.pow_mul 8,
            Nat.mul_comm k, Nat.pow_mul 8]
      _ ≤ 2^(7*k) * (8^10)^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) budget)
      _ = (2^7 * 8^10)^k := by rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ (13^10)^k := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have aux : 2^r * 8^k ≤ 13^k := by
    exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge bound (Nat.pow_lt_pow_left h (by decide))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=2) (n:=k) (by decide))
  rw [Nat.mul_left_comm, ← Nat.mul_pow]
  exact Nat.le_trans aux (growth k)

#print axioms step
#print axioms gain

end SerialPoolTransfer
