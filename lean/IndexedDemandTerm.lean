import Mathlib.Data.Fintype.BigOperators

namespace IndexedDemandTerm

/-- A bit position of an output word is supplied by r. The physical
row on the actual address is violated precisely by the wrong guess. -/
def Rows {I J K B : Type} (t : I → J → K → B → Bool)
    (j : J) (k : K)
    (u : I → B → Bool → Prop) : Prop :=
  ∀ a b c r, ¬(u a r (!(t a b c r)) ∧ j = b ∧ k = c)

theorem exactRead {I J K B : Type} (t : I → J → K → B → Bool)
    (i : I) (j : J) (k : K) (out : B → Bool)
    (u : I → B → Bool → Prop)
    (gates : ∀ a r q, u a r q ↔ i = a ∧ out r = q) :
    Rows t j k u ↔ out = t i j k := by
  constructor
  · intro h
    funext r
    have bad : out r ≠ !(t i j k r) := by
      intro e
      exact h i j k r ⟨(gates i r _).mpr ⟨rfl,e⟩,rfl,rfl⟩
    cases a : out r <;> cases b : t i j k r <;> simp [a,b] at bad ⊢
  · rintro rfl' a b c r ⟨h,rfl,rfl⟩
    obtain ⟨rfl,e⟩ := (gates _ _ _).mp h
    rw [rfl'] at e
    cases z : t i j k r <;> simp [z] at e

/-- If outputs at a suffix of unused addresses are ignored, it is
enough to enforce the lookup and reject requests outside the prefix. -/
theorem padded {I J K B : Type} (t t' : I → J → K → B → Bool)
    (ok : I → J → K → Prop)
    (same : ∀ a b c, ok a b c → t a b c = t' a b c)
    (i : I) (j : J) (k : K) (out : B → Bool)
    (u : I → B → Bool → Prop)
    (gates : ∀ a r q, u a r q ↔ i = a ∧ out r = q) :
    (ok i j k ∧ Rows t j k u) ↔ (ok i j k ∧ out = t' i j k) := by
  rw [exactRead t i j k out u gates]
  exact and_congr_right fun h => by rw [same i j k h]

/-- One fixed interpretation of a variable clause mask, with all
existential witness data already hidden in the relation accepts. -/
theorem enoughSlots {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    (encode : (A → B → Bool) → S → Bool)
    (accepts : (S → Bool) → A → (B → Bool) → Prop)
    (correct : ∀ t a y, accepts (encode t) a y ↔ y = t a) :
    2 ^ (Fintype.card B * Fintype.card A) ≤ (2 : ℕ) ^ Fintype.card S := by
  classical
  have h : Function.Injective encode := by
    intro t t' e
    funext a
    apply (correct t' a (t a)).mp
    rw [← e]
    exact (correct t a _).mpr rfl
  simpa [Fintype.card_fun, pow_mul] using Fintype.card_le_of_injective encode h

#print axioms IndexedDemandTerm.exactRead
#print axioms IndexedDemandTerm.padded
#print axioms IndexedDemandTerm.enoughSlots

end IndexedDemandTerm
