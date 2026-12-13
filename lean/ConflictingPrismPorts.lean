import Std

namespace ConflictingPrismPorts

/-- When at least one other factor remains, replacing a negative-determinant envelope
    (cap 1/2, width 1/3) by (3/4, 27/100) can only increase the work bound.
    Here 50 and 27 are 75 times the width divided by its cap. -/
theorem replace_one (j k : Nat) (h : j + k ≥ 1) :
    2 * (50*j + 27*k + 50) ≤ 3 * (50*j + 27*k + 27) := by omega

/-- Clearing the bound ((1+x)/(1+x/36)) / 3 ≤ 18/19 on a high site
    after a tilted query. Its activity x=p/q is at most two. -/
theorem retry_two (p q : Nat) (h : p ≤ 2*q) :
    19 * 12 * (q+p) ≤ 18 * (36*q+p) := by omega

/-- The at-least-three factor case on the same subproblem. -/
theorem high_degree (m : Nat) (h : 3 ≤ m) : 4*m ≤ 3*2^(m-1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h' : 3 ≤ m
    · have hs : (m-1).succ = m := by omega
      have e : 2^m = 2^(m-1)*2 := by rw [←Nat.pow_succ,hs]
      have ih' := ih h'
      rw [Nat.succ_sub_one,e]
      omega
    · have e : m = 2 := by omega
      subst m
      decide

/-- At a disagreement with raw rows (1,1),(2,1), the row scaling cost p/q
    must be at least four if the first-column pair ratio is at most a half.
    Thus a cap of two cannot handle the original unit-activity site. -/
theorem forced_cost (p q : Nat) (hq : 0 < q) (h : 2 * (2 * q) ≤ p) : 2*q < p := by omega

#print axioms replace_one
#print axioms retry_two
#print axioms high_degree
#print axioms forced_cost

end ConflictingPrismPorts
