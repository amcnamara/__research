import Mathlib.Data.ZMod.Basic

/-!
Distance charge for affine disjunctions that enforce the two sign axes.
For each clause the first two evaluations come from two satisfying
extensions, and the pair (c,d) records the cross evaluations.
-/

namespace TwoAxesAtTheGenuineAddress

/-- Choose the same right-side-one equation on both words. -/
theorem bothTrue (c d : ZMod 2) :
    ∃ i j : ZMod 2, i + j * d = 1 ∧ i * c + j = 1 := by
  by_cases hc : c = 1
  · exact ⟨1, 0, by simp [hc]⟩
  by_cases hd : d = 1
  · exact ⟨0, 1, by simp [hd]⟩
  have hz (a : ZMod 2) (h : a ≠ 1) : a = 0 := by
    revert a
    decide
  exact ⟨1, 1, by simp [hz c hc, hz d hd]⟩

variable {V : Type*} [AddCommGroup V]

/-- If opposite nonzero signs appear in an affine image contained in
the axes, every point in the image is one of those two. -/
theorem thirdPoint (a b u v : V) (ha : a ≠ 0) (hb : b ≠ 0)
    (axis : u = 0 ∨ v = 0)
    (translate : a - u = 0 ∨ b - v = 0) :
    (u = a ∧ v = 0) ∨ (u = 0 ∧ v = b) := by
  simp only [sub_eq_zero] at translate
  rcases axis with h | h
  · rcases translate with e | e
    · exact (ha (e.trans h)).elim
    · exact Or.inr ⟨h, e.symm⟩
  · rcases translate with e | e
    · exact Or.inl ⟨e.symm, h⟩
    · exact (hb (e.trans h)).elim

/-- A flat on a single pair of axes fits one axis or one line. -/
theorem projected (S : V → V → Prop)
    (axis : ∀ x y, S x y → x = 0 ∨ y = 0)
    (affine : ∀ a b u v, S a 0 → S 0 b → S u v → S (a-u) (b-v)) :
    (∀ u v, S u v → u = 0) ∨ (∀ u v, S u v → v = 0) ∨
    ∃ a b, ∀ u v, S u v → (u = a ∧ v = 0) ∨ (u = 0 ∧ v = b) := by
  by_cases hl : ∀ u v, S u v → u = 0
  · exact Or.inl hl
  by_cases hr : ∀ u v, S u v → v = 0
  · exact Or.inr (Or.inl hr)
  push_neg at hl hr
  obtain ⟨a, w, s, ha⟩ := hl
  obtain ⟨t, b, r, hb⟩ := hr
  have hw := (axis a w s).resolve_left ha
  have ht := (axis t b r).resolve_right hb
  subst w t
  refine Or.inr (Or.inr ⟨a, b, ?_⟩)
  intro u v huv
  exact thirdPoint a b u v ha hb (axis u v huv) (axis _ _ (affine a b u v s r huv))

#print axioms bothTrue
#print axioms thirdPoint
#print axioms projected

end TwoAxesAtTheGenuineAddress
