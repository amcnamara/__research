import Std.Tactic

namespace ObservedPlanarNamingBudget

/-- Both integers are in units of 4^30. Excess includes the factor 16 from
the strict 45/16 voting cutoff. Saving is the mean reduction on a touched star. -/
def excess : Nat := 85228883805281280
def saving : Nat := 131601329038838464
def passes (h r : Nat) : Prop := h * ((7*r+6)*excess) < 160*r*saving
instance (h r : Nat) : Decidable (passes h r) := inferInstanceAs (Decidable (_ < _))

theorem propagate (h base : Nat) (atBase : passes h base) (slope : h*(7*excess) ≤ 160*saving)
    {r : Nat} (hr : base ≤ r) : passes h r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold passes at *
  have more := Nat.mul_le_mul_left d slope
  simp only [Nat.mul_add, Nat.add_mul] at *
  simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] at *
  omega

theorem hard_all {r : Nat} (h : 1 ≤ r) : passes 19 r :=
  propagate 19 1 (by decide) (by decide) h

theorem hard_registered {r : Nat} (h : 23 ≤ r) : passes 34 r :=
  propagate 34 23 (by decide) (by decide) h

theorem hard_larger {r : Nat} (h : 103 ≤ r) : passes 35 r :=
  propagate 35 103 (by decide) (by decide) h

theorem soft_all {r : Nat} (h : 1 ≤ r) : passes 16 r :=
  propagate 16 1 (by decide) (by decide) h

theorem soft_registered {r : Nat} (h : 9 ≤ r) : passes 32 r :=
  propagate 32 9 (by decide) (by decide) h

#print axioms hard_all
#print axioms hard_registered
#print axioms hard_larger
#print axioms soft_all
#print axioms soft_registered
end ObservedPlanarNamingBudget
