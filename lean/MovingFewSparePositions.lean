import Init

namespace MovingFewSparePositions

variable {A : Type}

def cube (f : A → Bool) : List (A → A) → A → Bool
| [], x => f x
| s :: S, x => cube f S x ^^ cube f S (s x)

theorem unchanged (f : A → Bool) (s : A → A) (S : List (A → A))
    (hf : ∀ x, f (s x) = f x)
    (hc : ∀ t ∈ S, ∀ x, t (s x) = s (t x)) (x : A) :
    cube f S (s x) = cube f S x := by
  induction S generalizing x with
  | nil => exact hf x
  | cons t S ih =>
    have rest := ih (fun u hu => hc u (by simp [hu]))
    simp only [cube, hc t (by simp) x, rest]

theorem unused (f : A → Bool) (s : A → A) (S : List (A → A))
    (hs : s ∈ S) (hf : ∀ x, f (s x) = f x)
    (hc : ∀ t ∈ S, ∀ x, t (s x) = s (t x)) (x : A) :
    cube f S x = false := by
  induction S generalizing x with
  | nil => simp at hs
  | cons t S ih =>
    have rest : ∀ u ∈ S, ∀ y, u (s y) = s (u y) :=
      fun u hu => hc u (by simp [hu])
    rw [List.mem_cons] at hs
    rcases hs with h|h
    · subst t
      rw [cube, unchanged f s S hf rest x]
      simp
    · simp [cube, ih h rest]

def total (x : A) : List (A → Bool) → Bool
| [] => false
| f :: fs => f x ^^ total x fs

theorem distributes (S : List (A → A)) (f g : A → Bool) (x : A) :
    cube (fun z => f z ^^ g z) S x = (cube f S x ^^ cube g S x) := by
  induction S generalizing x with
  | nil => rfl
  | cons t S ih =>
    rw [cube,ih,ih,cube,cube]
    cases cube f S x <;> cases cube g S x <;>
      cases cube f S (t x) <;> cases cube g S (t x) <;> rfl

theorem cancellation (fs : List (A → Bool)) (S : List (A → A))
    (hc : ∀ s ∈ S, ∀ t ∈ S, ∀ x, t (s x) = s (t x))
    (hu : ∀ f ∈ fs, ∃ s ∈ S, ∀ x, f (s x) = f x) (x : A) :
    cube (fun y => total y fs) S x = false := by
  induction fs with
  | nil =>
    clear hu
    induction S generalizing x with
    | nil => rfl
    | cons t S ih =>
      have e := ih (fun s hs u hu => hc s (by simp [hs]) u (by simp [hu]))
      simp only [cube, e, Bool.false_xor]
  | cons f fs ih =>
    obtain ⟨s,hs,hf⟩ := hu f (by simp)
    change cube (fun y => f y ^^ total y fs) S x = false
    rw [distributes, unused f s S hs hf (hc s hs),
      ih (fun g hg => hu g (by simp [hg]))]
    rfl

#print axioms unused
#print axioms cancellation

end MovingFewSparePositions
