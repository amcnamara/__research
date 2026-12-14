/-!
On active prefix coordinates, M records which extra heads flip.
The noLine hypothesis excludes a rank-one derivative. The separate bit
is the projected coefficient of the first possible suffix guard.
-/
namespace PackingGuardLabels

variable {I J A : Type} [DecidableEq A]

structure Heads (I J A : Type) where
  label : I → A
  marked : J → Option A
  move : (I → Bool) → J → Bool
  additive : ∀ p q j, move (fun i => p i ^^ q i) j = (move p j ^^ move q j)
  noLine : ∀ (a : A) (p : I → Bool),
    (∀ i, p i = true → label i = a) →
    (∀ j, move p j = true → marked j = some a) →
    ∀ i, p i = false

variable (H : Heads I J A)

def part (p : I → Bool) (a : A) (i : I) :=
  if H.label i = a then p i else false

def code (p : I → Bool) (q : J → Bool) (b : Bool) : Bool × (A → J → Bool) :=
  (b, fun a j => H.move (part H p a) j ^^
    (if H.marked j = some a then q j else false))

variable {p p' : I → Bool} {q q' : J → Bool} {b b' : Bool}

theorem early (eq : code H p q b = code H p' q' b') (i : I) : p i = p' i := by
  let a := H.label i
  let delta := fun t => part H p a t ^^ part H p' a t
  have support : ∀ t, delta t = true → H.label t = a := by
    intro t ht
    by_cases e : H.label t = a
    · exact e
    · simp [delta, part, e] at ht
  have image : ∀ j, H.move delta j = true → H.marked j = some a := by
    intro j hj
    by_cases e : H.marked j = some a
    · exact e
    · have h := congrArg (fun c => c.2 a j) eq
      simp only [code, if_neg e, Bool.xor_false] at h
      rw [show H.move delta j = _ from H.additive _ _ j, h] at hj
      simp at hj
  have h := H.noLine a delta support image i
  simp [delta, part, a] at h
  exact h

theorem recover (eq : code H p q b = code H p' q' b') :
    b = b' ∧ (∀ i, p i = p' i) ∧
    ∀ j a, H.marked j = some a → q j = q' j := by
  refine ⟨congrArg Prod.fst eq, early H eq, ?_⟩
  intro j a active
  have h := congrArg (fun c => c.2 a j) eq
  have hp : p = p' := funext (early H eq)
  simp [code, hp, active] at h
  exact h

#print axioms early
#print axioms recover

end PackingGuardLabels
