import PhysicalPnp.Machine

namespace PhysicalPnp.ConeLoader

/-- A polynomial-time machine locates the deadline as its final head coordinate.
Its work tape and answer bit are unrestricted. -/
def Deadline (p : Polynomial ℕ) : Prop :=
  ∃ (C : Machine) (b : Polynomial ℕ), ∀ x : Word, ∃ u ≤ b.eval x.length, ∃ a : Bool,
    (C.run (C.initial x []) u).control = .halt a ∧
    (C.run (C.initial x []) u).pos = Int.ofNat (p.eval x.length)

/-- The same timer reaches the deadline on every public input and certificate. Its bound
depends only on the length of the public input before the delimiter. -/
def PairDeadline (p : Polynomial ℕ) : Prop :=
  ∃ (C : Machine) (b : Polynomial ℕ), ∀ x w : Word, ∃ u ≤ b.eval x.length, ∃ a : Bool,
    (C.run (C.initial x w) u).control = .halt a ∧
    (C.run (C.initial x w) u).pos = Int.ofNat (p.eval x.length)

theorem PairDeadline.single {p : Polynomial ℕ} (clock : PairDeadline p) : Deadline p := by
  obtain ⟨C,b,works⟩ := clock
  exact ⟨C,b,fun x => works x []⟩

end PhysicalPnp.ConeLoader
