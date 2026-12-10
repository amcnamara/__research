import Std

namespace OppositeBitsOnASquareRing

abbrev Pair := Bool × Bool
def val (b : Bool) : Nat := if b then 1 else 0
def step (p q : Pair) : Prop := val q.1 + val p.2 = val p.1 + val q.2

/-- A square carrying oppositely marked wires copies both bits at its next ports. -/
theorem next_eq (p q : Pair) (opposite : p.1 ≠ p.2) (balanced : step p q) : q = p := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [step,val]

inductive Along : Pair → List Pair → Prop where
  | nil (p) : Along p []
  | cons {p q rest} : step p q → Along q rest → Along p (q :: rest)

/-- Start at either of the two ring stages pinned by the old complement bit. -/
theorem constant (p : Pair) (xs : List Pair) (opposite : p.1 ≠ p.2)
    (h : Along p xs) : ∀ q ∈ xs, q = p := by
  induction h with
  | nil => simp
  | cons edge _ ih =>
    have eq := next_eq _ _ opposite edge
    subst_vars
    intro q hq
    rcases List.mem_cons.mp hq with first | later
    · exact first
    · exact ih opposite q later

#print axioms next_eq
#print axioms constant
end OppositeBitsOnASquareRing
