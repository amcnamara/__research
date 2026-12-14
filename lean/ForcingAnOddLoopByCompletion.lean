/-! A labelled walk condenses in a signed graph closed under nonzero shortcuts. -/
namespace ForcingAnOddLoopByCompletion

variable {V : Type} {E : V → V → Bool → Prop}

inductive Walk (E : V → V → Bool → Prop) : V → V → Bool → Prop where
  | empty (x) : Walk E x x false
  | next {x y z a b} : E x y a → Walk E y z b → Walk E x z (a ^^ b)

def Closed (E : V → V → Bool → Prop) : Prop :=
  ∀ {x y z a b}, E x y a → E y z b → E x z (a ^^ b) ∨ (x = z ∧ (a ^^ b) = false)

theorem shortcut (h : Closed E) {x y p} (w : Walk E x y p) :
    E x y p ∨ (x = y ∧ p = false) := by
  induction w with
  | empty => exact Or.inr ⟨rfl, rfl⟩
  | @next x y z a b edge _ ih =>
    rcases ih with yz | ⟨rfl,rfl⟩
    · exact h edge yz
    · cases a <;> exact Or.inl edge

theorem oddLoop (h : Closed E) {x} (w : Walk E x x true) :
    E x x true := by
  rcases shortcut h w with yes | ⟨_,bad⟩
  · exact yes
  · contradiction

/-- An internal complementary edge cancels the selected opposite value
when no ports leave a full square. -/
theorem square (empty pair : Bool) :
    (pair ^^ (pair ^^ empty)) = empty := by
  cases pair <;> cases empty <;> rfl

#print axioms shortcut
#print axioms oddLoop
#print axioms square

end ForcingAnOddLoopByCompletion
