import Std

namespace TranslatingAnActiveClique

variable {ι : Type} [DecidableEq ι]

def sparse (c : ι → Bool) : Prop :=
  ∀ i j, i ≠ j → c i = true → c j = false

def unitAt (i : ι) (j : ι) := decide (i = j)

theorem shift (other : ∀ i : ι, ∃ j, i ≠ j) (w : ι → Bool) (pass : ι → Prop)
    (works : ∀ c, sparse c →
      sparse (fun i => c i ^^ w i) ∧ ∀ i, (c i ^^ w i) = true → pass i) :
    (∀ i, w i = false) ∧ (∀ i, pass i) := by
  have one (i : ι) : sparse (unitAt i) := by
    intro j k h hj
    have eq : i = j := of_decide_eq_true hj
    subst j
    exact decide_eq_false h
  have zero (i : ι) : w i = false := by
    cases hi : w i with
    | false => rfl
    | true =>
      obtain ⟨j,h⟩ := other i
      have hj0 : (false ^^ w j) = false :=
        (works (fun _ => false) (by intro _ _ _ hx; contradiction)).1 i j h
          (by simp [hi])
      have hj : w j = false := by simpa using hj0
      have impossible := (works (unitAt j) (one j)).1 i j h
        (by simp [unitAt, Ne.symm h, hi])
      simp [unitAt, hj] at impossible
  exact ⟨zero,fun i => (works (unitAt i) (one i)).2 i (by simp [unitAt, zero i])⟩

#print axioms shift

end TranslatingAnActiveClique
