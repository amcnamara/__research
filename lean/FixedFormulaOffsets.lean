import Std

namespace FixedFormulaOffsets

/-- The Boolean sum of true literals in a proper clause lies in [0,3].
Disabling the clause modifies only the first residue. -/
theorem activation (s : Int) (lo : 0 ≤ s) (hi : s ≤ 3) (on : Bool) :
    let r := s + if on then 0 else 10
    ((r % 3 ≠ 0 ∨ r % 5 ≠ 0) ↔ (on = false ∨ s ≠ 0)) ∧
    r % 5 = s % 5 ∧ r % 3 = (s + if on then 0 else 1) % 3 := by
  cases on <;> simp <;> omega

def pinRow (b u v a d z : Bool) : Bool :=
  (a != u) || (d != v) || (z == (b ^^ u ^^ v))

theorem pin (b a d z : Bool) :
    (∀ u v, pinRow b u v a d z = true) ↔ z = (b ^^ a ^^ d) := by
  constructor
  · intro h
    simpa [pinRow] using h a d
  · rintro rfl u v
    cases a <;> cases d <;> cases u <;> cases v <;> simp [pinRow]

/-- In the four rows of a balanced pin the two signs in each chosen pair
of positions determine a unique row (u,v). -/
def forbidden (b u v : Bool) : Bool × Bool × Bool :=
  (u, v, !(b ^^ u ^^ v))

def pair (i : Fin 3) (r : Bool × Bool × Bool) : Bool × Bool :=
  if i = 0 then (r.2.1,r.2.2) else if i = 1 then (r.1,r.2.2) else (r.1,r.2.1)

theorem balance :
    ∀ (b : Bool) (i : Fin 3) (a d : Bool),
      ∃ u v : Bool, pair i (forbidden b u v) = (a,d) ∧
        ∀ x y : Bool, pair i (forbidden b x y) = (a,d) → (u,v) = (x,y) := by
  decide

/-- Only one of the two implications is switched on. -/
def switch (l x c z : Bool) : Bool :=
  (!l || !x || !z) && (!l || x || z) && (l || !c || z) && (l || c || !z)

theorem controlled :
    ∀ l x c z, switch l x c z = true ↔ z = (if l then !x else c) := by
  decide

/-- Intersection populations by size 0, 1, 2, 3 with one changed signed triple.
The hypotheses are equality of total, singleton and pair counts and a surplus
at that triple. At least four clauses differ after common entries cancel. -/
theorem pairTrade (a b c d u v w x : Nat)
    (total : a+b+c+d = u+v+w+x)
    (singletons : b+2*c+3*d = v+2*w+3*x)
    (pairs : c+3*d = w+3*x)
    (changed : x < d) : 4*(d-x) ≤ a+b+c+d := by
  omega

end FixedFormulaOffsets

#print axioms FixedFormulaOffsets.activation
#print axioms FixedFormulaOffsets.pin
#print axioms FixedFormulaOffsets.balance
#print axioms FixedFormulaOffsets.controlled
#print axioms FixedFormulaOffsets.pairTrade
