import Std

/-! Project arbitrary upper and lower pins on the two chains under each
blue fork. A is the type of arms, O the type of literal occurrences. -/
namespace MergedForkPrefix

variable {A O : Type} (arm : O → A) (rank : O → Nat)
  (enabled : A → Prop) (low high : O → Prop) (test : (O → Prop) → Prop)

/-- Occurrences that are permitted to be one on the fixed starts. -/
def available (x : O) : Prop :=
  enabled (arm x) ∧ ∀ y, arm y = arm x → rank y ≤ rank x → ¬ low y

def allowed (y : O → Prop) : Prop :=
  (∀ x, y x → enabled (arm x)) ∧
  (∀ x z, y x → arm z = arm x → rank z ≤ rank x → y z) ∧
  (∀ x, y x → ¬ low x)

theorem greatest :
    allowed arm rank enabled low (available arm rank enabled low) ∧
    ∀ y, allowed arm rank enabled low y → ∀ x, y x → available arm rank enabled low x := by
  constructor
  · refine ⟨fun _ hx => hx.1, ?_, fun x hx => hx.2 x rfl (Nat.le_refl _)⟩
    intro x z hx hzx hr
    refine ⟨hzx.symm ▸ hx.1, ?_⟩
    intro b hb rb
    exact hx.2 b (hb.trans hzx) (Nat.le_trans rb hr)
  · intro y h x hx
    exact ⟨h.1 x hx, fun b hb rb => h.2.2 b (h.2.1 x b hx hb rb)⟩

theorem project (up : ∀ y w : O → Prop, (∀ x, y x → w x) → test y → test w) :
    (∃ y, allowed arm rank enabled low y ∧ (∀ x, high x → y x) ∧ test y) ↔
    (∀ x, high x → available arm rank enabled low x) ∧
      test (available arm rank enabled low) := by
  have h := greatest arm rank enabled low
  constructor
  · rintro ⟨y, hy, hp, ht⟩
    exact ⟨fun x hx => h.2 y hy x (hp x hx), up y _ (h.2 y hy) ht⟩
  · intro hp
    exact ⟨_, h.1, hp⟩

end MergedForkPrefix

#print axioms MergedForkPrefix.project
