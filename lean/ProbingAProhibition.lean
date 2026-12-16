/- Gate covering, activation, and lengths in the variable part of the
   earlier-sign address list. Raw placement is the one in SafeFindAddress. -/
namespace ProbingAProhibition

def fires (u v w p q : Bool) :=
  (u && !v) || (v && !w) || (w && u) || (!u && !p) || (p && !q) || (q && !u)
    || (!v && !p) || (w && q)

theorem cover (u v w p q : Bool) : fires u v w p q = true := by
  cases u <;> cases v <;> cases w <;> cases p <;> cases q <;> decide

def mark (r a b : Bool) := xor (xor r a) b

theorem on (x r u v a b : Bool) :
    ((u != a) || (v != b) || (mark x u v == mark r a b)) =
    ((u != a) || (v != b) || (x == r)) := by
  cases x <;> cases r <;> cases u <;> cases v <;> cases a <;> cases b <;> rfl

def block (x r u v w p q : Bool) :=
  let gate := fun i j a b => (i != a) || (j != b) || (mark x i j == mark r a b)
  gate u v true false && gate v w true false && gate w u true true &&
  gate u p false false && gate p q true false && gate q u true false &&
  gate v p false false && gate w q true true

theorem exact_row (x r u v w p q : Bool) :
    block x r u v w p q = (x == r) := by
  simp only [block, on]
  by_cases h : x = r
  · simp [h]
  have z : (x == r) = false := by simp [h]
  rw [z]
  cases u <;> cases v <;> cases w <;> cases p <;> cases q <;> rfl

theorem middle (u v r a b : Bool) :
    (mark r u v == mark r a b) = (xor u v == xor a b) := by
  cases u <;> cases v <;> cases r <;> cases a <;> cases b <;> rfl

/-- The start of the upper row, the offset common to its marks, and
    the name count are parameters. Indices i,j already include the digit
    spacing, so a distance of three sites is six positions. -/
def name (pitch base names i j : Nat) (u v : Bool) :=
  let a := if u == v then i else j
  let c := if u == v then j else names+i
  base + pitch*a + 1944*c + (if v then 3 else 0)

def cost (p b n x : Nat) (s : Bool) :=
  name p b n x (x+6) true (!s) + name p b n (x+6) (x+12) s false

theorem change (p b n x : Nat) :
    cost p b n x true + (1944*12 + 3) = cost p b n x false + (12*p + 1944*(2*n)) := by
  simp only [cost, name, Bool.not_true, Bool.not_false, beq_self_eq_true,
    Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
  simp [Nat.mul_add]
  omega

theorem balanced (p b n x y : Nat) (s : Bool) :
    cost p b n x s + cost p b n y (!s) =
    cost p b n x (!s) + cost p b n y s := by
  have := change p b n x
  have := change p b n y
  cases s <;> simp only [Bool.not_true, Bool.not_false] <;> omega

#print axioms exact_row
#print axioms middle
#print axioms change
#print axioms balanced
end ProbingAProhibition
