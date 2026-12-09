import Std.Tactic

namespace HallPunctureCompanionDescent

/-- One common response reduces the levels at every puncture of the original
rectangle. Its cost bound permits the companion's last positive report to die. -/
theorem an_expensive_puncture {E B : Type} [Nonempty E] (base : Nat)
    (cost : B → Nat) (level : E → B → Nat)
    (floor : ∀ e b, base + cost b ≤ level e b)
    (reply : ∀ b, (∀ e, level e b ≤ base + cost b) →
      ∃ b', cost b ≤ cost b' + 1 ∧ ∀ e, level e b' + 1 ≤ level e b) :
    ∀ b, ∃ e, base + cost b < level e b := by
  classical
  have go : ∀ k b, cost b = k → ¬ (∀ e, level e b ≤ base + cost b) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b hk cap
      obtain ⟨b', price, step⟩ := reply b cap
      let e := Classical.choice (inferInstance : Nonempty E)
      have low := floor e b'
      have hi := cap e
      have drop := step e
      apply ih (cost b') (by omega) b' rfl
      intro f
      have next := step f
      have old := cap f
      omega
  intro b
  apply Classical.byContradiction
  intro denied
  exact go (cost b) b rfl (fun e => Nat.le_of_not_gt (fun h => denied ⟨e, h⟩))

#print axioms an_expensive_puncture
end HallPunctureCompanionDescent
