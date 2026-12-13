import Init

namespace PrimeLiftCycle

def upper (x : Int) := 5 - 13*x
def lower (x : Int) := -5 + 13*x

/-- A connected pair sees only six external edges. -/
theorem couple {x y : Int}
    (lo : -12 ≤ upper x + lower y)
    (hi : upper x + lower y ≤ 12) : x = y := by
  unfold upper lower at *
  omega

/-- The opposite charges have already been identified within each row.
    Either an upper or a lower square supplies the stronger inequality. -/
def square (x y : Int) : Prop :=
  (∃ c : Int, 7 ≤ c ∧ upper x + upper y + c ≤ 16) ∨
  (∃ d : Int, d ≤ -7 ∧ -16 ≤ lower x + lower y + d)

theorem exclusive {x y : Int} (pair : -12 ≤ upper x + upper y)
    (test : square x y) : x + y = 1 := by
  unfold upper at pair
  rcases test with ⟨c, hc, cost⟩ | ⟨d, hd, cost⟩
  · unfold upper at cost
    omega
  · unfold lower at cost
    omega

theorem forced {k : Nat} {u : Nat → Int}
    (path : ∀ j < 2*k, -12 ≤ upper (u j) + upper (u (j+1)) ∧
      square (u j) (u (j+1)))
    (close : -12 ≤ upper (u (2*k)) + upper (u 0))
    (first : 0 ≤ u 0) :
    (∀ j ≤ 2*k, u j = ↑(j%2)) ∧ ¬ square (u (2*k)) (u 0) := by
  have alt (j : Nat) (hj : j ≤ 2*k) :
      u j = if j%2 = 0 then u 0 else 1-u 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨a, b⟩ := path j (by omega)
      have step := exclusive a b
      split at prev <;> split <;> omega
  have base := alt (2*k) (by omega)
  have endeq : u (2*k) = u 0 := by
    split at base <;> omega
  have start : u 0 = 0 := by
    unfold upper at close
    omega
  constructor
  · intro j hj
    have h := alt j hj
    split at h <;> omega
  · intro e
    have := exclusive close e
    omega

end PrimeLiftCycle

#print axioms PrimeLiftCycle.couple
#print axioms PrimeLiftCycle.exclusive
#print axioms PrimeLiftCycle.forced
