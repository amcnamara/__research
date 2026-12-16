import Std.Tactic

/-! Selected exclusions versus an ordinary response that realizes every
syntactically eligible mask. No global agreement assumption. -/
namespace RareFrozen

structure Test (X C Y : Type) where
  pick : X → C
  fits : C → Y → Prop
  eligible : C → Prop
  complete : C → Y
  fills : ∀ c, eligible c → fits c (complete c)
  zero : Y
  minimal : ∀ c, (eligible c ∧ ¬fits c zero) ↔ complete c ≠ zero
  valid : C → X → Prop
  offer : ∀ c x, valid c x → eligible c
  d : X → Y
  sound : ∀ c x, valid c x → ¬ fits c (d x)
  answer : X → Y
  lower : X → Bool
  truth : X → Bool
  defect : ∀ x, truth x = false ↔ valid (pick x) x
  main : ∀ x, lower x = true → answer x = zero

variable {X C Y : Type} (a : Test X C Y)

/-- The actual lower answer on every selected offer is one.
A discrepancy upstairs occurs precisely when the pattern forces it. -/
theorem realized (lo : ∀ x, a.lower x = true)
    (out : ∀ x, a.d x = a.complete (a.pick x)) (x : X) :
    a.truth x = a.lower x ∧ a.answer x = a.zero ∧
      (a.d x ≠ a.answer x ↔ a.eligible (a.pick x) ∧ ¬ a.fits (a.pick x) a.zero) := by
  have no : ¬ a.valid (a.pick x) x := by
    intro v
    apply a.sound _ _ v
    rw [out]
    exact a.fills _ (a.offer _ _ v)
  have h := a.main x (lo x)
  refine ⟨?_,h,?_⟩
  · rw [lo]
    cases u : a.truth x with
    | true => rfl
    | false => exact False.elim (no ((a.defect x).mp u))
  rw [h,out]
  exact (a.minimal _).symm

/-- It suffices here for the selector to hit the particular code. -/
theorem noFullFace (out : ∀ x, a.d x = a.complete (a.pick x))
    (F : X → Prop) (c : C) (onto : ∃ x, F x ∧ a.pick x = c) :
    ¬ (∀ x, F x → a.valid c x) := by
  obtain ⟨x,hx,rfl⟩ := onto
  intro all
  have v := all x hx
  apply a.sound _ _ v
  rw [out]
  exact a.fills _ (a.offer _ _ v)

/-- The lower bound is for a strategy which meets every eligible
selected pattern, without inspecting any of the proposed inference lines. -/
theorem forced (lo : ∀ x, a.lower x = true)
    (meets : ∀ x, a.eligible (a.pick x) → a.fits (a.pick x) (a.d x))
    (x : X) (nonzero : a.complete (a.pick x) ≠ a.zero) :
    a.d x ≠ a.answer x := by
  obtain ⟨yes,miss⟩ := (a.minimal _).mpr nonzero
  rw [a.main x (lo x)]
  intro eq
  exact miss (eq ▸ meets x yes)

theorem allZero (lo : ∀ x, a.lower x = true) (out : ∀ x, a.d x = a.zero)
    (c : C) (common : ∀ x, a.valid c x) (x : X) (selected : a.pick x = c) :
    a.d x = a.answer x ∧ a.truth x ≠ a.lower x := by
  have v : a.valid (a.pick x) x := by rw [selected]; exact common x
  rw [a.main x (lo x), out, lo, (a.defect x).mpr v]
  exact ⟨rfl,Bool.false_ne_true⟩

end RareFrozen

#print axioms RareFrozen.realized
#print axioms RareFrozen.noFullFace
#print axioms RareFrozen.forced
#print axioms RareFrozen.allZero
