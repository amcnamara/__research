import Std

namespace TwoSelectorPrism

/- The type of the internal word can depend on the attachment. Its
   coordinates include names absent in a restricted residual. -/
variable {A I : Type} {W : I → Type}
variable (left right : I → A)
variable (table : (i : I) → Bool → Bool → Option (W i))

/-- Each missing table entry forbids just its endpoint assignment. -/
def exclusions (x : A → Bool) : Prop :=
  ∀ i a b, table i a b = none → x (left i) ≠ a ∨ x (right i) ≠ b

theorem present {x : A → Bool} (ok : exclusions left right table x) (i : I) :
    table i (x (left i)) (x (right i)) ≠ none := by
  intro bad
  exact (ok i _ _ bad).elim (fun h => h rfl) (fun h => h rfl)

def read {V : Type} (entry : Option V) (h : entry ≠ none) : V :=
  match entry with
  | some a => a
  | none => False.elim (h rfl)

theorem reads {V : Type} (entry : Option V) (h : entry ≠ none) :
    entry = some (read entry h) := by
  cases entry with
  | some _ => rfl
  | none => exact False.elim (h rfl)

/-- Take the entries at the same selector word in every table. No
    injectivity, distinctness or consistency of the endpoint maps is needed. -/
theorem simultaneous {x : A → Bool} (ok : exclusions left right table x) :
    ∃ w : (i : I) → W i, ∀ i, table i (x (left i)) (x (right i)) = some (w i) := by
  exact ⟨fun i => read _ (present left right table ok i),
         fun i => reads _ (present left right table ok i)⟩

/-- For fixed arbitrary pins, 'valid' includes all local clauses and pins.
    Each queried table has both a soundness and a completeness obligation. -/
theorem projection (valid : (i : I) → Bool → Bool → W i → Prop)
    (sound : ∀ i a b w, table i a b = some w → valid i a b w)
    (complete : ∀ i a b w, valid i a b w → table i a b ≠ none)
    (x : A → Bool) :
    exclusions left right table x ↔
        ∃ w : (i : I) → W i, ∀ i, valid i (x (left i)) (x (right i)) (w i) := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := simultaneous left right table h
    exact ⟨w,fun i => sound i _ _ _ (hw i)⟩
  · rintro ⟨w,hw⟩ i a b bad
    by_cases eq : x (left i) = a
    · right
      intro eq'
      subst a
      subst b
      exact complete i _ _ _ (hw i) bad
    · exact Or.inl eq

#print axioms present
#print axioms reads
#print axioms simultaneous
#print axioms projection

end TwoSelectorPrism
