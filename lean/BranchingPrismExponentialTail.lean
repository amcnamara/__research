import Std

namespace BranchingPrismExponentialTail

/-- The comparison of consecutive increments at and beyond degree four. -/
theorem descending (d : Nat) (h : 4 ≤ d) :
    400 * 1200^d ≤ 373 * 1227^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd : 4 ≤ d
    · specialize ih hd
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    · have e : d = 3 := by omega
      subst d
      decide

/-- Uniform probability generating function increment at z=17/16.
    The upper bound is exact at d=4 for the dominating trial. -/
theorem cap (d : Nat) :
    6553600000000 * 1227^d ≤
    6553600000000 * 1200^d + 193017569841 * 1600^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases hd : 4 ≤ d
    · have bound := descending d hd
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      omega
    · have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide

def a : Nat := 4097 * (6553600000000 + 193017569841)
def b : Nat := 4096 * 6553600000000

/-- Weight both the initial call and every attempted product by 4097/4096. -/
theorem geometric :
    b < a ∧ 2*a < 3*b ∧
    16*4097*a ≤ 17*4096*(2*b-a) ∧
    8*4097*a ≤ 9*4096*(3*b-2*a) := by
  decide

#print axioms descending
#print axioms cap
#print axioms geometric
end BranchingPrismExponentialTail
