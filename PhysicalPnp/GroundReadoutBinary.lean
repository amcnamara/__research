import Mathlib.Data.Fin.Basic

/-! An explicit list of two-literal conditions on Boolean spin coordinates.
Repeating a literal expresses a pin. -/

namespace PhysicalPnp.GroundReadoutBinary

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Lit n × Lit n

def clause (c : Clause n) (x : Fin n → Bool) : Bool :=
  (x c.1.1 == c.1.2) || (x c.2.1 == c.2.2)

def holds (cs : List (Clause n)) (x : Fin n → Bool) : Prop :=
  ∀ c ∈ cs, clause c x = true

theorem check (cs : List (Clause n)) (x : Fin n → Bool) :
    cs.all (fun c => clause c x)=true ↔ holds cs x := List.all_eq_true

end PhysicalPnp.GroundReadoutBinary
