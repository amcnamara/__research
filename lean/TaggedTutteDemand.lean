import Init

/- The last linear system in the public Tutte compiler.  V is the
   pre-quotient syndrome space, l the pullback of the parity of the labels
   belonging to one odd component.  The conclusion gives one tag per
   original menu, including those collapsed by earlier period removal. -/
namespace TaggedTutteDemand

variable {I V : Type}

def sumBool (f : I → Bool) : List I → Bool
  | [] => false
  | i :: is => xor (f i) (sumBool f is)

theorem distribute (f g : I → Bool) (is : List I) :
    sumBool (fun i => xor (f i) (g i)) is = xor (sumBool f is) (sumBool g is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [sumBool, ih]
    cases f i <;> cases g i <;> cases sumBool f is <;> cases sumBool g is <;> rfl

theorem demand (sites : List I) (legal : I → V → Prop)
    (hit : I → V → Bool) (removed inC : I → Bool)
    (l : V → Bool) (offset : I → Bool) (y : V) (dummy : Bool)
    (row : ∀ i s, legal i s → xor (l s) (offset i) = hit i s)
    (target : xor (l y) (sumBool offset sites) = dummy)
    (odd : xor dummy (sumBool inC sites) = true)
    (covered : ∀ i s, legal i s → removed i = false → hit i s = inC i)
    (apart : ∀ i, removed i = true → inC i = false) :
    ∃ b : I → Bool, (∀ i s, legal i s → xor (l s) (b i) = (removed i && hit i s)) ∧
      xor (l y) (sumBool b sites) = true := by
  have assoc : ∀ a b c : Bool, xor a (xor b c) = xor (xor a b) c := by decide
  refine ⟨fun i => xor (offset i) (inC i), ?_, ?_⟩
  · intro i s hs
    rw [assoc, row i s hs]
    cases h : removed i with
    | false =>
      rw [covered i s hs h]
      cases inC i <;> rfl
    | true =>
      rw [apart i h]
      cases hit i s <;> rfl
  · rw [distribute, assoc, target, odd]

#print axioms distribute
#print axioms demand
end TaggedTutteDemand
