import Std.Tactic

namespace ParallelBankSignCosts

def splitCost (left right : List Nat) : Nat :=
  (left.map (fun a => (right.map (min a)).sum)).sum

theorem split_one (a b c : Nat) : min a (b + c) ≤ min a b + min a c := by
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

theorem row_bound (a : Nat) (right : List Nat) :
    min a right.sum ≤ (right.map (min a)).sum := by
  induction right with
  | nil => simp
  | cons b rest ih =>
    simp only [List.sum_cons, List.map_cons]
    exact Nat.le_trans (split_one a b rest.sum) (Nat.add_le_add_left ih _)

/-- Each pair of sign classes gets its own optimized pivot. -/
theorem bank_partition_bound (left right : List Nat) :
    min left.sum right.sum ≤ splitCost left right := by
  induction left with
  | nil => simp [splitCost]
  | cons a rest ih =>
    change min (a + rest.sum) right.sum ≤ (right.map (min a)).sum + splitCost rest right
    have h := split_one right.sum a rest.sum
    rw [Nat.min_comm right.sum (a + rest.sum), Nat.min_comm right.sum a,
        Nat.min_comm right.sum rest.sum] at h
    exact Nat.le_trans h (Nat.add_le_add (row_bound a right) ih)

/-- The signed coordinate assignment puts every vulnerable bit in one class per bank. -/
theorem concentrated_attains (a b : Nat) :
    splitCost [a, 0] [b, 0] = min a b := by
  simp [splitCost]

#print axioms bank_partition_bound
#print axioms concentrated_attains

end ParallelBankSignCosts
