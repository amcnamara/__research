import Std

namespace ThirdReading
abbrev F := Fin 3

def path (w x : F) : List F → Prop
 | [] => True
 | y :: ys => (x = w ∨ y = 0) ∧ path w y ys

theorem emptyTail {w x : F} (h : w ≠ 0) (start : x ≠ w) (ys : List F)
    (p : path w x ys) : ∀ a ∈ ys, a = 0 := by
  induction ys generalizing x with
  | nil => simp
  | cons y ys ih =>
    have hy := p.1.resolve_left start
    subst y
    intro a ha
    rcases List.mem_cons.mp ha with e | m
    · exact e
    · exact ih (Ne.symm h) p.2 _ m

/-- At flux one, a prefix break before or at the second reversed departure
kills the remainder. Else the physical second trit has its fixed value. -/
def one (m y z : F) : Bool :=
  let a := 2*m+1
  (y == m+1) || (y == a && z == a+1) ||
    (y == a-1 && z == a+1) || (y == 0-a && z == 1) || z == m+1-y

def admitted (m x y z : F) : Bool := x == y || z == x-1 || one m y z

def absent (m x y z : F) : Bool :=
  if m == 0 then z == 0 && ((x == 0 && y == 2) || (x == 2 && y == 0))
  else if m == 1 then
    (z == 0 && ((x == 0 && y == 1) || (x == 2 && (y == 0 || y == 1)))) ||
      (x == 2 && y == 1 && z == 2)
  else x == 1 && y == 2 && z == 2

set_option maxHeartbeats 5000000

/-- A is the sum on the first run through index m. If the named jump is one or two,
all its predecessors in that run are two. -/
theorem fluxOne : ∀ m u v A z : F,
    let y := 2*m+1+A+u+v
    (u ≠ 2 → v = 0 ∧ A = u) →
    (v ≠ 0 → u = 2 ∧ A = 2*m+v) →
    (v ≠ 2 → z = y+A+1) → one m y z = true := by
  decide +kernel

theorem missing : ∀ m x y z : F, admitted m x y z = !absent m x y z := by
  decide +kernel

theorem fixedThird : ∀ z : F, admitted 1 2 1 z = (z == 1) ∧ admitted 2 2 1 z = true := by
  decide +kernel

theorem cap : ∀ m x y z u v w : F,
    absent m x y z = true → absent m u v w = true →
    absent m (0-x-u) (0-y-v) (0-z-w) = true → x = u ∧ y = v ∧ z = w := by
  decide +kernel

/-- Necessary endpoint test for the permuted example with target (1,0,0).
Stretches have lengths congruent to two, zero, two respectively. -/
def permuted (y a b : F) : Bool :=
  let d := 2+a-b
  let q := 1-b+y
  let f0 := (d == y-1 || y == 0) && (y != 0 || d == a-b)
  let f1 := a == 2 || q == a-1 || b-y-q == a
  let l0 := y == 2 || (y == 1 && d == 0 && a-b == 0)
  let r0 := d == 0-y && (y == 2 || (y == 0 && a-b == 0))
  let l1 := a == 2 || (b-y == 0 && q == a-1)
  let r1 := q == 0-a && (a == 2 || b-y == 0)
  let l2 := b == 2 || y-a == 2*(b-1)
  let r2 := b == 2 || y-a == 0-2*b
  f0 && f1 && (l0 || r2) && (l1 || r0) && (l2 || r1)

theorem excluded : ∀ y a b : F, permuted y a b = false := by
  decide +kernel

#print axioms emptyTail
#print axioms fluxOne
#print axioms missing
#print axioms fixedThird
#print axioms cap
#print axioms excluded
end ThirdReading
