import Std

/- The rank-one projection uses a single crossing zero section. Rank two
   requires both. All equalities are pointwise, avoiding function extensionality. -/
namespace TwoTransverseFactors

variable {X I : Type} (τ : X → X)
abbrev Row (X : Type) := X → Bool
def change (f : Row X) (x : X) := xor (f x) (f (τ x))
def fixedRow (f : Row X) := ∀ x, f (τ x) = f x
def transverse (a : Row X) := ∀ x, a (τ x) = !(a x)
def reset (a : Row X) (x : X) := if a x then τ x else x

theorem crossing (p : Row X) (h : ∀ x, τ (τ x) = x) (a b : Row X)
    (ha : transverse τ a) (hb : transverse τ b) (hp : ∀ x, p x = (a x && b x)) :
    ∀ x, change τ p x = !(xor (a x) (b x)) ∧ change τ p (τ x) = change τ p x := by
  intro x
  unfold change
  rw [h, hp x, hp (τ x), ha x, hb x]
  cases a x <;> cases b x <;> exact ⟨rfl,rfl⟩

theorem greedy (K : I → Row X) (a p : Row X)
    (hK : ∀ i, fixedRow τ (K i)) (ha : transverse τ a)
    (hp : ∀ x, a x = false → p x = false)
    (x : X) (hx : ∀ i, K i x = false) :
    a (reset τ a x) = false ∧ p (reset τ a x) = false ∧
    ∀ i, K i (reset τ a x) = false := by
  have az : a (reset τ a x) = false := by
    unfold reset
    cases e : a x with
    | false => exact e
    | true => exact (ha x).trans (by rw [e]; rfl)
  refine ⟨az,hp _ az,?_⟩
  intro i
  unfold reset
  cases a x with
  | false => exact hx i
  | true => exact (hK i x).trans (hx i)

theorem both (K : I → Row X) (a b p t : Row X) (hp : ∀ x, p x = (a x && b x)) :
    (∃ x, (∀ i, K i x = false) ∧ t x = false ∧ p x = false) ↔
    (∃ x, (∀ i, K i x = false) ∧ t x = false ∧ a x = false) ∨
    (∃ x, (∀ i, K i x = false) ∧ t x = false ∧ b x = false) := by
  constructor
  · rintro ⟨x,h,tz,pz⟩
    rw [hp x] at pz
    cases e : a x with
    | false => exact Or.inl ⟨x,h,tz,e⟩
    | true =>
      rw [e] at pz
      exact Or.inr ⟨x,h,tz,pz⟩
  · rintro (⟨x,h,tz,a0⟩ | ⟨x,h,tz,b0⟩)
    · exact ⟨x,h,tz,(hp x).trans (by rw [a0]; rfl)⟩
    · exact ⟨x,h,tz,(hp x).trans (by rw [b0]; cases a x <;> rfl)⟩

def mix (k p t : Row X) (u v : Bool) : Row X :=
  fun x => xor (k x) (xor (u && p x) (v && t x))

private theorem distribute : ∀ a b c d e u v : Bool,
    xor (xor a (xor (u && b) (v && c))) (xor a (xor (u && d) (v && e))) =
      xor (u && xor b d) (v && xor c e) := by decide

theorem kernel (k p t : Row X) (hk : fixedRow τ k)
    (independent : ∀ u v : Bool, (∀ x,
        xor (u && change τ p x) (v && change τ t x) = false) →
          u = false ∧ v = false) (u v : Bool) :
    fixedRow τ (mix k p t u v) ↔ u = false ∧ v = false := by
  constructor
  · intro h
    apply independent
    intro x
    unfold change
    rw [← distribute (k x)]
    have e := h x
    unfold mix at e
    rw [hk x] at e
    rw [e]
    exact (by cases xor (k x) (xor (u && p x) (v && t x)) <;> rfl)
  · rintro ⟨rfl,rfl⟩ x
    unfold mix
    rw [hk x]
    rfl

#print axioms crossing
#print axioms greedy
#print axioms both
#print axioms kernel

end TwoTransverseFactors
