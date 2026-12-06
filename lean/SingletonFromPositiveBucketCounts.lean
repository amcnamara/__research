import Std.Tactic

namespace SingletonFromPositiveBucketCounts

/-- Every other trial flag contributes to `rest`. Removing one flag uses a new
    positive threshold on the remaining wires with the same integer cutoff. -/
theorem positive_singleton (rest one two : Nat) (a : one ≤ 1) (b : two ≤ one) :
    (one = 1 ∧ rest + one + two ≤ rest + one) ↔ one = 1 ∧ two = 0 := by
  omega

theorem positive_skip (rest one two : Nat) (a : one ≤ 1) (b : two ≤ one) :
    (rest + one + two ≤ rest + two ∨ two = 1) ↔ ¬(one = 1 ∧ two = 0) := by
  omega

#print axioms positive_singleton
#print axioms positive_skip
end SingletonFromPositiveBucketCounts
