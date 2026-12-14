import Std

namespace TwoAnonymousTernaryPermutations

/-- Recover an affine coordinate from three arbitrarily labelled lines. -/
theorem relabel (f : Fin 3 → Fin 3) (hf : ∀ ⦃i j⦄, f i = f j → i = j) :
    ∃ a c : Fin 3, a ≠ 0 ∧ ∀ i, f i = a*i+c := by
  have small : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      y-x ≠ 0 ∧ x = (y-x)*0+x ∧ y = (y-x)*1+x ∧ z = (y-x)*2+x := by decide
  obtain ⟨h, h₀, h₁, h₂⟩ := small (f 0) (f 1) (f 2)
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (hf e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (hf e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (hf e))
  refine ⟨f 1 - f 0, f 0, h, ?_⟩
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂

/-- Opposite matchings in a recovered shift must have the same slope. -/
theorem pair (f g : Fin 3 → Fin 3) (hf : ∀ ⦃i j⦄, f i = f j → i = j)
    (hg : ∀ ⦃i j⦄, g i = g j → i = j) (apart : ∀ i, f i ≠ g i) :
    ∃ a b c : Fin 3, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ i, f i = a*i+c) ∧ (∀ i, g i = a*i+c+b) := by
  obtain ⟨a,c,ha,F⟩ := relabel f hf
  obtain ⟨d,e,_,G⟩ := relabel g hg
  have law : ∀ u v w z : Fin 3, (∀ i : Fin 3, u*i+v ≠ w*i+z) →
      z-v ≠ 0 ∧ ∀ i, w*i+z = u*i+v+(z-v) := by decide
  obtain ⟨ne,eq⟩ := law a c d e (by
    intro i
    rw [← F, ← G]
    exact apart i)
  exact ⟨a,e-c,c,ha,ne,F,fun i => (G i).trans (eq i)⟩

#print axioms relabel
#print axioms pair

end TwoAnonymousTernaryPermutations
