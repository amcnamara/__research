import Std.Tactic

namespace IndependentOracleRows

/-- A single independently programmable choice at each named row. -/
inductive Choices {α : Type} : List (α × α) → List α → Prop where
  | nil : Choices [] []
  | left (a b : α) {rows values} : Choices rows values →
      Choices ((a, b) :: rows) (a :: values)
  | right (a b : α) {rows values} : Choices rows values →
      Choices ((a, b) :: rows) (b :: values)

def product {α : Type} (mul : α → α → α) (unit : α) : List α → α
  | [] => unit
  | a :: rest => mul a (product mul unit rest)

theorem first_choices {α : Type} (rows : List (α × α)) :
    Choices rows (rows.map Prod.fst) := by
  induction rows with
  | nil => exact .nil
  | cons ab rows ih => exact .left ab.1 ab.2 ih

/-- Apply with multiplication of strictly positive transition probabilities.
A fixed incoming mass on every independent true/reference hybrid identifies
each earlier on-path probability, including at the once-missed sibling. -/
theorem independent_factors_equal {α : Type} (mul : α → α → α) (unit : α)
    (cancelLeft : ∀ a b c, mul a b = mul a c → b = c)
    (cancelRight : ∀ a b c, mul a c = mul b c → a = b)
    (rows : List (α × α)) :
    (∀ xs ys, Choices rows xs → Choices rows ys →
      product mul unit xs = product mul unit ys) →
    ∀ p ∈ rows, p.1 = p.2 := by
  induction rows with
  | nil => simp
  | cons pair rows ih =>
    rcases pair with ⟨a, b⟩
    intro fixed
    have first := first_choices rows
    have hab : a = b := cancelRight a b _
      (fixed _ _ (.left a b first) (.right a b first))
    have tail : ∀ xs ys, Choices rows xs → Choices rows ys →
        product mul unit xs = product mul unit ys := by
      intro xs ys hx hy
      exact cancelLeft a _ _ (fixed _ _ (.left a b hx) (.left a b hy))
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst p
      exact hab
    · exact ih tail p h

#print axioms independent_factors_equal

end IndependentOracleRows
