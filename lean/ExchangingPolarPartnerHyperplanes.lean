/- The direction space may include normals outside the star. -/
namespace ExchangingPolarPartnerHyperplanes

variable {V : Type} (add : V → V → V) (p q : V → Bool)

def linear (f : V → Bool) : Prop := ∀ x y, f (add x y) = (f x ^^ f y)

def shear (z x : V) : V := if p x = q x then x else add x z

theorem common (hp : linear add p) (hq : linear add q)
    (x y : V) (a : p x = true) (b : q y = true) :
    ∃ z, p z = true ∧ q z = true := by
  cases c : q x with
  | true => exact ⟨x, a, c⟩
  | false =>
    cases d : p y with
    | true => exact ⟨y, d, b⟩
    | false =>
      exact ⟨add x y, by rw [hp, a, d]; rfl, by rw [hq, c, b]; rfl⟩

theorem fixed (z x : V) (a : p x = q x) : shear add p q z x = x := if_pos a

theorem exchange (hp : linear add p) (hq : linear add q)
    (z x : V) (a : p z = true) (b : q z = true) :
    p (shear add p q z x) = q x ∧ q (shear add p q z x) = p x := by
  unfold shear
  cases h : p x <;> cases g : q x <;> simp [hp x z, hq x z, h, g, a, b]

theorem twice (hp : linear add p) (hq : linear add q)
    (cancel : ∀ x y, add (add x y) y = x)
    (z x : V) (a : p z = true) (b : q z = true) :
    shear add p q z (shear add p q z x) = x := by
  have h := exchange add p q hp hq z x a b
  rw [shear, h.1, h.2]
  by_cases e : p x = q x
  · rw [if_pos e.symm, fixed add p q z x e]
  · rw [if_neg (Ne.symm e), shear, if_neg e, cancel]

#print axioms common
#print axioms fixed
#print axioms exchange
#print axioms twice
end ExchangingPolarPartnerHyperplanes
