/- Evaluate a linear combination of public equations at a fixed selector c.
   shift z x y models z + x + y over the binary field. -/
namespace AffineSupportFromPairs

variable {X : Type} (shift : X → X → X → X) (f : X → Bool)

def cubic (z x y : X) : Bool :=
  (f x && f y) && (f z ^^ f (shift z x y))

theorem product (l m : X → Bool)
    (hl : ∀ z x y, l (shift z x y) = (l z ^^ l x ^^ l y))
    (hm : ∀ z x y, m (shift z x y) = (m z ^^ m x ^^ m y))
    (z x y : X) :
    cubic shift (fun p => l p && m p) z x y = false := by
  simp only [cubic, hl, hm]
  cases l x <;> cases m x <;> cases l y <;> cases m y <;>
    cases l z <;> cases m z <;> rfl

def score (z : X) : List (X × X) → Bool
  | [] => false
  | (x,y) :: rest => cubic shift f z x y ^^ score (shift z x y) rest

def finish (z : X) : List (X × X) → X
  | [] => z
  | (x,y) :: rest => finish (shift z x y) rest

theorem telescope (b : Bool) (z : X) (pairs : List (X × X))
    (flat : ∀ p ∈ pairs, f p.1 = b ∧ f p.2 = b) :
    score shift f z pairs = (b && (f z ^^ f (finish shift z pairs))) := by
  induction pairs generalizing z with
  | nil =>
    rw [score, finish]
    cases b <;> cases f z <;> rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy⟩ := flat (x,y) (List.mem_cons_self)
    change f x = b at hx
    change f y = b at hy
    have more : ∀ p ∈ ps, f p.1 = b ∧ f p.2 = b :=
      fun p hp => flat p (List.mem_cons_of_mem _ hp)
    rw [score, finish, ih _ more, cubic, hx, hy]
    cases b <;> cases f z <;> cases f (shift z x y) <;>
      cases f (finish shift (shift z x y) ps) <;> rfl

theorem recover (b : Bool) (z : X) (pairs : List (X × X))
    (flat : ∀ p ∈ pairs, f p.1 = b ∧ f p.2 = b) (start : f z = b)
    (stop : f (finish shift z pairs) = false) :
    score shift f z pairs = b := by
  rw [telescope shift f b z pairs flat, start, stop]
  cases b <;> rfl

#print axioms product
#print axioms telescope
#print axioms recover
end AffineSupportFromPairs
