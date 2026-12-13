import Std

/-! Local color budgets and a disjointness charge for a list of product proposals. -/
namespace ExchangedPrismRotations

-- A matching uses columns a,b,c in rows 0,1,2. Its home colors are a,b+1,c+2.
theorem slopes : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    (b = a+1 ∧ c = a+2 ∧ a ≠ b+1 ∧ a ≠ c+2 ∧ b+1 ≠ c+2)
    ∨ (b+1 = a ∧ c+2 = a) := by decide

-- Exchanging one position of a monochrome triple cannot remove both duplicates.
theorem reject (outgoing incoming : Bool) :
    3 - outgoing.toNat + incoming.toNat ≠ 1 := by
  cases outgoing <;> cases incoming <;> decide

-- In a transversal the exact color test is just equality of the two wire bits.
theorem contact (outgoing incoming : Bool) :
    1 - outgoing.toNat + incoming.toNat = 1 ↔ outgoing = incoming := by
  cases outgoing <;> cases incoming <;> decide

-- The inverse of a bijective tag list routes every single requested wire uniquely.
theorem singleton : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    (decide (a=d)).toNat + (decide (b=d)).toNat + (decide (c=d)).toNat = 1 := by decide

-- At an all-equal tag list, count choices of a rotation emitting the common bit.
theorem equalCount : ∀ a : Fin 3, ∀ b : Bool,
    (decide (decide (a=0) = b)).toNat + (decide (decide (a=1) = b)).toNat +
    (decide (decide (a=2) = b)).toNat = if b then 1 else 2 := by decide

-- If the nominally balanced shores choose one contact per cell except at one vertex,
-- counting selected edges on the two shores enforces a singleton there too.
theorem oneException (regular special : Nat) (h : regular + special = regular + 1) :
    special = 1 := Nat.add_left_cancel h

def squares (xs : List Nat) := (xs.map (fun x => x*x)).sum

private theorem cross (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2*x*(x+k)+k*k = x*x+(x+k)*(x+k) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k x, Nat.mul_assoc, Nat.two_mul]
      omega
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2*(y+k)*y+k*k = (y+k)*(y+k)+y*y := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k y, Nat.mul_assoc, Nat.two_mul]
      omega
    omega

private theorem pairs (x : Nat) (xs : List Nat) :
    2*x*xs.sum ≤ xs.length*(x*x) + squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons y ys ih =>
    have hy := cross x y
    have hs : squares (y::ys) = y*y+squares ys := by simp [squares]
    rw [List.sum_cons, Nat.mul_add, hs, List.length_cons, Nat.succ_mul ys.length]
    omega

theorem rectangle (xs : List Nat) (T W : Nat)
    (cover : T ≤ xs.sum) (cost : squares xs ≤ W) : T*T ≤ xs.length*W := by
  have hs : xs.sum*xs.sum ≤ xs.length*squares xs := by
    clear cover cost
    induction xs with
    | nil => simp
    | cons x ys ih =>
      have h := pairs x ys
      have he : squares (x::ys) = x*x+squares ys := by simp [squares]
      rw [List.sum_cons, Nat.add_mul, Nat.mul_add, Nat.mul_add, he,
          List.length_cons, Nat.succ_mul, Nat.mul_add]
      rw [Nat.mul_assoc, Nat.two_mul] at h
      rw [Nat.mul_comm ys.sum x]
      omega
  exact Nat.le_trans (Nat.mul_le_mul cover cover) (Nat.le_trans hs (Nat.mul_le_mul_left _ cost))

#print axioms slopes
#print axioms reject
#print axioms contact
#print axioms singleton
#print axioms equalCount
#print axioms oneException
#print axioms rectangle
end ExchangedPrismRotations
