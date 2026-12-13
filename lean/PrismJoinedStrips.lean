import Std

namespace PrismJoinedStrips

/-- One row of the even transfer, multiplied on the right by an outer product. -/
def attach (w : Int × Int) (c : Int × Int) : Int × Int :=
  let x := w.1 * c.1 + w.2 * c.2
  (2*x, x)

def row (a : Int) : Int × Int := (2*a, a)

/-- Both endpoint rows with the common factor (2,1) propagate this way. -/
theorem signedAndOrdinary (a : Int) :
    attach (row a) (11, 6) = row (28*a) ∧
    attach (row a) (10, 7) = row (27*a) ∧
    attach (row a) (-1, 2) = row 0 ∧
    attach (row a) (0, 1) = row a := by
  simp [attach, row]
  omega

/-- The number of repeated L regions beyond the first, before the last shared test. -/
def repeatFactor (step : Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => step * repeatFactor step a n

theorem scale (step a n : Nat) : repeatFactor step a n = step^n*a := by
  induction n with
  | zero => simp [repeatFactor]
  | succ n ih => simp [repeatFactor, ih, Nat.pow_succ', Nat.mul_assoc]

/-- A and D are the ordinary and signed exterior sums. Carry both estimates
through any positive number of L regions without normalizing a signed entry. -/
theorem dominate (a d : Nat) (h : 7*d ≤ a) (n : Nat) :
    28 * repeatFactor 27 a (n+1) ≤ 27 * repeatFactor 28 a (n+1) ∧
    196*d ≤ repeatFactor 28 a (n+1) := by
  induction n with
  | zero =>
    simp only [repeatFactor]
    omega
  | succ n ih =>
    change 28*(27*repeatFactor 27 a (n+1)) ≤ 27*(28*repeatFactor 28 a (n+1)) ∧
        196*d ≤ 28*repeatFactor 28 a (n+1)
    omega

/-- The oriented masses before the common division by two. -/
theorem oneSign (a d n : Nat) (h : 7*d ≤ a) :
    98 * (27^(n+1)*a + d) ≤ 95 * (28^(n+1)*a) := by
  have ans := dominate a d h n
  rw [scale 27, scale 28] at ans
  omega

/-- Cross-multiplication gives probability at most 95/193. -/
theorem probability (x y : Nat) (h : 98*y ≤ 95*x) : 193*y ≤ 95*(x+y) := by
  omega

#print axioms signedAndOrdinary
#print axioms oneSign
#print axioms probability

end PrismJoinedStrips
