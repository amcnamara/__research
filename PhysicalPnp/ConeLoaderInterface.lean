import PhysicalPnp.Machine

namespace PhysicalPnp.ConeLoader

/-- A polynomial-time machine locates the deadline as its final head coordinate.
Its work tape and answer bit are unrestricted. -/
def Deadline (p : Polynomial ℕ) : Prop :=
  ∃ (C : Machine) (b : Polynomial ℕ), ∀ x : Word, ∃ u ≤ b.eval x.length, ∃ a : Bool,
    (C.run (C.initial x []) u).control = .halt a ∧
    (C.run (C.initial x []) u).pos = Int.ofNat (p.eval x.length)

end PhysicalPnp.ConeLoader
