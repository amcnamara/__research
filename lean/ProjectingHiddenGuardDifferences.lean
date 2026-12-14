/- A difference label on a public product is unique when the product moves.
   The hypotheses below separate that geometric step from column recovery. -/
namespace GuardProjection

variable {I J : Type} (d a : I → J → Bool) (m : I → Bool)

def Moves (i : I) := ∃ j, d i j = true

def recovered (j : J) (i : I) : Bool := m i && a i j

theorem exactColumn (hits : ∀ i, m i = true → a i = d i)
    (covers : ∀ i, Moves d i → m i = true) (j : J) (i : I) :
    recovered a m j i = d i j := by
  unfold recovered
  cases hp : m i with
  | true => rw [hits i hp, Bool.true_and]
  | false =>
    cases hv : d i j with
    | false => rfl
    | true =>
      have h := covers i ⟨j,hv⟩
      rw [hp] at h
      contradiction

/-- Tests are separated by one coordinate. The first case requires no new mask. -/
theorem retain [Decidable (∃ i, m i = false ∧ Moves d i)]
    (hits : ∀ i, m i = true → a i = d i)
    (split : ∃ s t j, d s j = true ∧ d t j = false ∧ Moves d t) :
    (∃ i, m i = false ∧ Moves d i) ∨
    (∃ j, (∀ i, recovered a m j i = d i j) ∧
      (∀ i, recovered a m j i = true → m i = true) ∧
      (∃ s, recovered a m j s = true) ∧
      (∃ t, recovered a m j t = false ∧ m t = true ∧ Moves d t)) := by
  by_cases bad : ∃ i, m i = false ∧ Moves d i
  · exact Or.inl bad
  have covers : ∀ i, Moves d i → m i = true := by
    intro i hi
    cases h : m i with
    | false => exact False.elim (bad ⟨i,h,hi⟩)
    | true => rfl
  obtain ⟨s,t,j,hs,ht,move⟩ := split
  have eq := exactColumn d a m hits covers j
  exact Or.inr ⟨j,eq,fun i h => covers i ⟨j,(eq i).symm.trans h⟩,
    ⟨s,(eq s).trans hs⟩,⟨t,(eq t).trans ht,covers t move,move⟩⟩

#print axioms exactColumn
#print axioms retain

end GuardProjection
