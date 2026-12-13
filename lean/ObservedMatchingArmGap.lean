import Std

namespace ObservedMatchingArmGap

/-- The even/odd masses of the ladders whose local mark is zero.
    These count lifts before the common factor from the core. -/
def counts : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
    let s := counts n
    (7*s.1 + 5*s.2, 5*s.1 + 7*s.2)

theorem characters (n : Nat) :
    (counts n).1 + (counts n).2 = 12 ^ n ∧
    (counts n).1 = (counts n).2 + 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [counts, Nat.pow_succ]
      omega

/-- The orientation change swaps the two weights, adding the distinguished ladder last. -/
def masses (n : Nat) : Nat × Nat :=
  let s := counts n
  (7*s.1 + 5*s.2, 5*s.1 + 3*s.2)

theorem stable_bias (n : Nat) :
    let p := masses (n + 2)
    2*(p.1 + p.2) < 5*p.2 ∧
    1000*p.2 < 401*(p.1 + p.2) ∧
    198*(p.1 + p.2) < 1000*(p.1 - p.2) := by
  have h := (characters n).2
  have positive : 0 < 2 ^ n := Nat.pow_pos (by decide)
  simp only [masses, counts]
  omega

#print axioms characters
#print axioms stable_bias

end ObservedMatchingArmGap
