import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-! A doubled half-integral vertex cover and its pinned subproblems. Values
0, 1 and 2 encode 0, one half and 1. A repeated endpoint is a genuine loop. -/
namespace PhysicalPnp.VerifierCoverRelax

abbrev Edges (n : ℕ) := List (Fin n × Fin n)
abbrev Pins (n : ℕ) := Fin n → Option Bool
abbrev Half (n : ℕ) := Fin n → Fin 3

def cost (u : Half n) : ℕ := ∑ i, (u i).val

def Feasible (E : Edges n) (p : Pins n) (u : Half n) : Prop :=
  (∀ e ∈ E, 2 ≤ (u e.1).val + (u e.2).val) ∧
  ∀ i b, p i=some b → (u i).val=if b then 2 else 0

end PhysicalPnp.VerifierCoverRelax
