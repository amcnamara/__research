import Std.Tactic

/-!
A local certificate is allowed to choose which member of a family is
rejected. Its verifier uses the predictor on lower words. The prediction
on those words is *not* assumed reliable.

The machine encoding, reduction to the defect test and time estimates
are separate. The value of a line below is its meaning in the genuine
execution at the chosen member. All well-formedness checks can be
included in the tests indexed by j.
-/

namespace FrozenColumn

abbrev Word := List Bool

structure Check (Instance Proof Test : Type) where
  actual : Word → Prop
  truth : Word → Bool
  predict : Word → Bool
  main : Instance → Word
  chosen : Proof → Instance
  aux : Proof → Test → Word
  enabled : Proof → Test → Prop
  on_main : ∀ z, actual (main z)
  on_aux : ∀ p j, enabled p j → actual (aux p j)
  shorter : ∀ p j, enabled p j → (aux p j).length < (main (chosen p)).length
  program : ∀ z, truth (main z) = true ↔
    ∃ p, ∀ j, enabled p j → predict (aux p j) = false
  line : Proof → Nat → Prop
  last : Proof → Nat
  local_rule : ∀ p,
    (∀ j, enabled p j → truth (aux p j) = false) →
    ∀ n, n ≤ last p → (∀ r, r < n → line p r) → line p n
  conclusion : ∀ p, line p (last p) → predict (main (chosen p)) = false

namespace Check

variable {I P J : Type} (C : Check I P J)

def valid (p : P) := ∀ j, C.enabled p j → C.truth (C.aux p j) = false

def error (x : Word) := C.actual x ∧ C.predict x ≠ C.truth x

def smallerError (p : P) :=
  ∃ j, C.enabled p j ∧ C.error (C.aux p j) ∧
    (C.aux p j).length < (C.main (C.chosen p)).length

theorem rejection (p : P) (hp : C.valid p) :
    C.predict (C.main (C.chosen p)) = false := by
  apply C.conclusion
  suffices all : ∀ n, n ≤ C.last p → C.line p n from all _ (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact fun hn => C.local_rule p hp n hn (fun i hil => ih i hil (by omega))

/-- Given a correct certificate, either the chosen input is wrong or
one of the predictor's positive replies to its tests is wrong. -/
theorem locate (p : P) (hp : C.valid p) :
    C.error (C.main (C.chosen p)) ∨ C.smallerError p := by
  by_cases all : ∀ j, C.enabled p j → C.predict (C.aux p j) = false
  · have accepted := (C.program (C.chosen p)).mpr ⟨p, all⟩
    exact Or.inl ⟨C.on_main _, by rw [C.rejection p hp, accepted]; decide⟩
  · right
    apply Classical.byContradiction
    intro no
    apply all
    intro j live
    apply Classical.byContradiction
    intro yes
    have bad : C.predict (C.aux p j) ≠ C.truth (C.aux p j) := by
      rw [hp j live]
      exact yes
    exact no ⟨j, live, ⟨C.on_aux p j live, bad⟩, C.shorter p j live⟩

/-- A positive prediction also suffices, even when its input differs
from the member selected by the proof. -/
theorem force (trigger : (∃ z, C.predict (C.main z) = true) ∨ ∃ p, C.valid p) :
    (∃ z, C.error (C.main z)) ∨ ∃ p, C.smallerError p := by
  by_cases lower : ∃ p, C.smallerError p
  · exact Or.inr lower
  left
  have useProof : ∀ p, C.valid p → ∃ z, C.error (C.main z) := by
    intro p hp
    exact ⟨_, (C.locate p hp).resolve_right (fun h => lower ⟨p, h⟩)⟩
  rcases trigger with ⟨z, yes⟩ | ⟨p, ok⟩
  · cases bit : C.truth (C.main z) with
    | false => exact ⟨z, C.on_main z, by rw [yes, bit]; decide⟩
    | true =>
      obtain ⟨p, transcript⟩ := (C.program z).mp bit
      apply useProof p
      intro j live
      apply Classical.byContradiction
      intro wrong
      have bad : C.predict (C.aux p j) ≠ C.truth (C.aux p j) := by
        rw [transcript j live]
        exact Ne.symm wrong
      exact lower ⟨p, j, live, ⟨C.on_aux p j live, bad⟩, C.shorter p j live⟩
  · exact useProof p ok

end Check
end FrozenColumn

#print axioms FrozenColumn.Check.rejection
#print axioms FrozenColumn.Check.locate
#print axioms FrozenColumn.Check.force
