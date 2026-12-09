import Std.Tactic

/- The two positive branch indicators and component-size estimate used to
   merge the raw and reduced graphs before the matching circuit. -/
namespace MatchingNullityStrata

def level (m d b : Nat) := max d (m-b)

theorem sparse_iff {m d r b : Nat} (forest : m = d+r) :
    level m d b = d ↔ r ≤ b := by
  simp only [level, Nat.max_eq_left]
  omega

theorem dense_weight {m d r b : Nat} (forest : m = d+r) (dense : b < r) :
    m = level m d b + b := by
  simp only [level]
  omega

theorem component_bound {n h c r size : Nat} (components : r + c = 2*n)
    (nonemptyOthers : size+c ≤ n+1) (sparse : r ≤ n+h-1) (hn : 0<n) : size ≤ h := by
  omega

theorem reverse_comparator (a b : Bool) :
    (!(a || b) || (b && !(a && b)), !(a || b) || (a && !(a && b))) = (!a,!b) := by
  cases a <;> cases b <;> decide

#print axioms sparse_iff
#print axioms dense_weight
#print axioms component_bound
#print axioms reverse_comparator
end MatchingNullityStrata
