import Std.Tactic

/-! Integer parts of sparse native update and connected dilution estimates. -/
namespace InactiveGuardCompletion

/-- Clearing the denominators of the always-accept and marked branches gives the actual
clause weight S+v. E is the positive excess envelope and 0 <= v <= E. -/
theorem marked_numerator (S E v : Nat) : S*E + E*v = E*(S+v) := by
  rw [Nat.mul_add, Nat.mul_comm S E]

/-- A default block contains at most three old names of the registered degree cap.
This is the strict bound on expected earlier blocks after all rejection candidates. -/
theorem previous_block_budget (L : Nat) (degree : L ≤ 3*2^200) :
    2^23*(2*L) < (2^227+1)-L := by omega

/-- A retained off-optimum triple can intersect at most three optimum matching triples. -/
theorem maximal_matching_residual (r bad lost : Nat)
    (chosen : bad ≤ r) (conflicts : lost ≤ 3*bad) : r-bad+lost ≤ 3*r := by omega

/-- Both diagonal entries of an inserted two-wire bridge have the stated ratio bounds. -/
theorem diagonal_splice (a b c : Nat) (determinant : b*c ≤ a*a) :
    a*a ≤ a*a+b*c ∧ a*a+b*c ≤ 2*(a*a) := by omega

/-- At most half the clause guards active incurs an extensive unary cost on YES. -/
theorem sparse_ambient_tail (m active : Nat) (few : 2*active ≤ m) :
    60*m+68*m ≤ 256*(m-active) := by omega

#print axioms marked_numerator
#print axioms previous_block_budget
#print axioms maximal_matching_residual
#print axioms diagonal_splice
#print axioms sparse_ambient_tail

end InactiveGuardCompletion
