import Std

namespace PrismTreeWeights

abbrev Counts := Nat × Nat

/-- Totals at the new root, vacant then occupied. -/
def join (children : List Counts) : Counts :=
  children.foldl (fun (a,b) (x,y) => (a*(x+y), b*x)) (1,1)

def leaf := join []

/-- The two rooted trees in order of physical vertex 7.
On the left, 6 sees 0, whose other children are 9 and 1.
On the right, 7 sees 6 and 2, with the three leaves at 1. -/
def tree : Bool → Counts
  | false => join [join [join [leaf, join [join [leaf],leaf,leaf]]],leaf]
  | true => join [join [join [leaf,leaf]],join [join [leaf,leaf,leaf]]]

theorem roots : tree false = (136,40) ∧ tree true = (153,45) := by decide

/-- From the previous spine pair, transfer across the next site and its tree. -/
def step (p : Counts) (x : Bool) : Counts :=
  ((p.1+p.2)*((tree x).1+(tree x).2),p.1*(tree x).1)

def common (p : Counts) : Counts := ((p.1+p.2)*22,p.1*17)

def scale (n : Nat) (p : Counts) : Counts := (p.1*n,p.2*n)

def factor (x : Bool) : Nat := if x then 9 else 8

theorem factor_step (p : Counts) (n : Nat) (x : Bool) :
    step (scale n p) x = scale (n*factor x) (common p) := by
  rcases p with ⟨a,b⟩
  cases x <;> simp only [step, scale, common, factor, roots.1, roots.2, ← Nat.add_mul,
    Bool.false_eq_true, if_false, if_true, Nat.reduceAdd]
  all_goals simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.reduceMul]

theorem all_sites (bits : List Bool) (n : Nat) (p : Counts) :
    bits.foldl step (scale n p) =
      scale (bits.foldl (fun a x => a*factor x) n)
        (bits.foldl (fun q _ => common q) p) := by
  induction bits generalizing p n with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.foldl_cons, factor_step, ih]

theorem two_sites : common (common (1,0)) = (858,374) := by decide

theorem central : (9:Nat)^108 > 2^18*8^108 ∧ 24*2^16 < (11:Nat)*2^18 := by decide

theorem separation :
    ((60253-10232:Nat)*10-500000-148)*65536 > 4*1000000 := by decide

#print axioms roots
#print axioms factor_step
#print axioms all_sites
#print axioms two_sites
#print axioms central
#print axioms separation
end PrismTreeWeights
