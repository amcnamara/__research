import Init

/- Two carry bits store one integer in {0,1,2}. Matching only their
   parity does not suffice when the count expression is regrouped. -/
namespace ReorderingBinaryCountCarries

abbrev Pair := Bool × Bool
abbrev Triple := Bool × Bool × Bool

def majority (x y p : Bool) : Bool := (x && y) ^^ ((x ^^ y) && p)

def column (a b c : Bool) (p : Pair) : Bool × Pair :=
  let s := a ^^ b ^^ p.1
  (s ^^ c ^^ p.2, majority a b p.1, majority s c p.2)

abbrev same (p q : Pair) : Prop :=
  (p.1 ^^ p.2) = (q.1 ^^ q.2) ∧ (p.1 && p.2) = (q.1 && q.2)

theorem exchange (a b c : Bool) (p q : Pair) (h : same p q) :
    (column a b c p).1 = (column a c b q).1 ∧
    same (column a b c p).2 (column a c b q).2 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  cases i <;> cases j <;> cases k <;> cases l <;>
    cases a <;> cases b <;> cases c <;> revert h <;> decide

def walk : List Triple → Pair → List Bool
  | [], _ => []
  | (a, b, c) :: tail, p =>
    (column a b c p).1 :: walk tail (column a b c p).2

def swap (k : Triple) : Triple := (k.1, k.2.2, k.2.1)

theorem columns (bits : List Triple) (p q : Pair) (h : same p q) :
    walk bits p = walk (bits.map swap) q := by
  induction bits generalizing p q with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,b,c⟩ := head
    have eq := exchange a b c p q h
    dsimp only [walk, List.map, swap]
    rw [eq.1, ih _ _ eq.2]

theorem parityAlone :
    let bits : List Triple := [(false, false, false), (false, false, false)]
    (false ^^ false) = (true ^^ true) ∧ walk bits (false, false) ≠ walk bits (true, true) :=
  by decide

#print axioms exchange
#print axioms columns
#print axioms parityAlone
end ReorderingBinaryCountCarries
