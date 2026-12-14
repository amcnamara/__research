import Lean.Elab.Tactic.Omega

namespace RestrictedTreeCrossings

/-- The marks indicate membership in a fixed cluster of the other layout. -/
inductive Tree where
  | leaf (marked : Bool)
  | node (left right : Tree)

namespace Tree

def population : Tree → Nat
  | leaf marked => if marked then 1 else 0
  | node s t => s.population + t.population

/-- Joins that survive deletion of unmarked leaves and unary vertices. -/
def joins : Tree → Nat
  | leaf _ => 0
  | node s t => s.joins + t.joins +
      (if s.population > 0 ∧ t.population > 0 then 1 else 0)

/-- At a split count each child with at least two marks, provided
its sibling also has a mark. A projection on a new bond needs both. -/
def charges : Tree → Nat
  | leaf _ => 0
  | node s t => s.charges + t.charges +
      (if s.population ≥ 2 ∧ t.population > 0 then 1 else 0) +
      (if t.population ≥ 2 ∧ s.population > 0 then 1 else 0)

theorem targetMultiplicity (t : Tree) : t.joins = t.population - 1 := by
  induction t with
  | leaf m => cases m <;> rfl
  | node s t hs ht =>
    rw [population, joins, hs, ht]
    split <;> omega

theorem oldMultiplicity (t : Tree) : t.charges = t.population - 2 := by
  induction t with
  | leaf m => cases m <;> rfl
  | node s t hs ht =>
    rw [population, charges, hs, ht]
    split <;> split <;> omega

#print axioms targetMultiplicity
#print axioms oldMultiplicity
end Tree
end RestrictedTreeCrossings
