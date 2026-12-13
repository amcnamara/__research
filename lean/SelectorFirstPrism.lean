import Std

/- Recover one full extension from any selected solution of the unpinned
   binary tables. Only the pieces with early private pins need fixed ends. -/
namespace SelectorFirstPrism

variable {A I : Type} {W : I → Type}
abbrev Word (A : Type) := A → Bool

def Pairs (ends : I → List A) (valid : (i : I) → Word A → W i → Prop)
    (x : Word A) (i : I) : Prop :=
  ∀ a ∈ ends i, ∀ b ∈ ends i,
    ∃ z w, valid i z w ∧ x a = z a ∧ x b = z b

theorem projects (ends : I → List A) (valid : (i : I) → Word A → W i → Prop)
    (x : Word A) (i : I) (w : W i) (hw : valid i x w) : Pairs ends valid x i := by
  intro a _ b _
  exact ⟨x,w,hw,rfl,rfl⟩

def read {V : Type} (o : Option V) (live : o ≠ none) : V :=
  match o with
  | some w => w
  | none => False.elim (live rfl)

theorem reads {V : Type} (o : Option V) (live : o ≠ none) : o = some (read o live) := by
  cases o with
  | some _ => rfl
  | none => exact False.elim (live rfl)

variable (ends : I → List A) (valid : (i : I) → Word A → W i → Prop)
  (base : Word A → Prop) (early : I → Bool) (pin : (i : I) → W i → Prop)
  (locality : ∀ i x z w, (∀ a ∈ ends i, x a = z a) → valid i z w → valid i x w)
  (closed : ∀ x i, Pairs ends valid x i → ∃ w, valid i x w)
  (done : ∀ i, early i = true → ∀ x z, base x → base z → ∀ a ∈ ends i, x a = z a)
  (free : ∀ i, early i = false → ∀ w, pin i w)
  (query : (i : I) → Word A → Option (W i))
  (sound : ∀ i x w, query i x = some w → valid i x w ∧ pin i w)
  (complete : ∀ i x w, valid i x w → pin i w → query i x ≠ none)

include locality closed done free sound complete in
theorem anySolution (x : Word A) (bx : base x) (hx : ∀ i, Pairs ends valid x i) :
    (∀ i, query i x ≠ none) ↔
      ∃ z, base z ∧ ∃ w : (i : I) → W i, ∀ i, valid i z (w i) ∧ pin i (w i) := by
  constructor
  · intro h
    exact ⟨x,bx,fun i => read _ (h i),fun i => sound i x _ (reads _ (h i))⟩
  · rintro ⟨z,bz,w,hw⟩ i
    cases h : early i with
    | false =>
      obtain ⟨v,hv⟩ := closed x i (hx i)
      exact complete i x v hv (free i h v)
    | true =>
      exact complete i x (w i)
        (locality i x z (w i) (done i h x z bx bz) (hw i).1) (hw i).2

#print axioms projects
#print axioms reads
#print axioms anySolution

end SelectorFirstPrism
