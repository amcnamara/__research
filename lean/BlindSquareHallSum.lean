import Std

namespace BlindSquareHallSum

def bit (x : Bool) : Nat := if x then 1 else 0

def forward (switch x y a b : Bool) : Prop :=
  (x = true → (if switch then b else a) = true) ∧
  (y = true → (if switch then a else b) = true)

instance (s x y a b : Bool) : Decidable (forward s x y a b) := by
  unfold forward
  infer_instance

/-- Two independent reciprocal square permutations charge the integer count on both shores. -/
theorem balance (x y a b : Bool) :
    (∃ f r : Bool, forward f x y a b ∧ forward r a b x y) ↔
    bit x + bit y = bit a + bit b := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

/-- Once a pair of values is balanced, every permitted forward pairing preserves both bits. -/
theorem pinned (s x y a b : Bool) (h : forward s x y a b)
    (equal : bit x + bit y = bit a + bit b) :
    x = (if s then b else a) ∧ y = (if s then a else b) := by
  revert h equal
  cases s <;> cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem two_equations (x y z : Bool) :
    (∃ t : Bool, bit x + bit y = bit t ∧ bit t + bit z = 1) ↔
    bit x + bit y + bit z = 1 := by
  cases x <;> cases y <;> cases z <;> decide

#print axioms balance
#print axioms pinned
#print axioms two_equations
end BlindSquareHallSum
