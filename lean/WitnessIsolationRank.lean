import Std.Tactic

/-! A monotone rank for a data- and coin-dependent table.
    At equal rank, positive upward closures recover every named output. -/
namespace WitnessIsolationRank

def rank (cap phase localCount : Nat) := (cap+1)*phase+localCount

theorem phase_strict {cap p p' a b : Nat} (hp : p < p') (ha : a ≤ cap) :
    rank cap p a < rank cap p' b := by
  have h := Nat.mul_le_mul_left (cap+1) (show p+1 ≤ p' from hp)
  rw [Nat.mul_succ] at h
  unfold rank
  omega

theorem rank_step {cap p p' a b : Nat} (hp : p ≤ p') (ha : a ≤ cap)
    (within : p = p' → a ≤ b) :
    rank cap p a ≤ rank cap p' b ∧
    (rank cap p a = rank cap p' b → p = p' ∧ a = b) := by
  by_cases eq : p = p'
  · subst p'
    have hab := within rfl
    unfold rank
    omega
  · have strict := phase_strict (cap := cap) (a := a) (b := b) (by omega : p < p') ha
    omega

def upward {α : Type} (le : α → α → Prop) (r : α → Nat) (f : α → Prop)
    (k : Nat) (x : α) := ∃ z, le z x ∧ r z = k ∧ f z

theorem positive_lookup {α : Type} (le : α → α → Prop) (r : α → Nat) (f : α → Prop)
    (refl : ∀ z, le z z) (plateau : ∀ z x, le z x → r z = r x → f z → f x) (x : α) :
    upward le r f (r x) x ↔ f x := by
  constructor
  · rintro ⟨z,hz,e,yes⟩
    exact plateau z x hz e yes
  · intro yes
    exact ⟨x,refl x,rfl,yes⟩

theorem positive_lookup_monotone {α : Type} (le : α → α → Prop) (r : α → Nat)
    (f : α → Prop) (trans : ∀ a b c, le a b → le b c → le a c)
    (k : Nat) {x y : α} (xy : le x y) :
    upward le r f k x → upward le r f k y := by
  rintro ⟨z,hz,e,yes⟩
  exact ⟨z,trans z x y hz xy,e,yes⟩

#print axioms rank_step
#print axioms positive_lookup
#print axioms positive_lookup_monotone
end WitnessIsolationRank
