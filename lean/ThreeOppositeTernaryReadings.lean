import Std

namespace ThreeReversals

abbrev F := Fin 3

-- All minimum triples have a zero-free realization precisely on their union.
theorem support {α : Type} (choices : List (List α)) (w : α → F) :
    (∀ L ∈ choices, ∀ x ∈ L, w x ≠ 0) ↔
    (∀ x ∈ choices.flatten, w x ≠ 0) := by
  constructor
  · intro h x hx
    obtain ⟨L, hL, hmem⟩ := List.mem_flatten.mp hx
    exact h L hL x hmem
  · intro h L hL x hx
    exact h x (List.mem_flatten.mpr ⟨L,hL,hx⟩)

theorem equal : ∀ a b c : F, a+b+c=0 →
    ((a≠0 ∧ b≠0 ∧ c≠0) ↔ (a=b ∧ b=c ∧ a≠0)) := by decide

-- The translation by -k is fixed by the designated zero.
theorem rejoin : ∀ a b k x v : F,
    ((a+b+k=0 ∧ x-k=v) ↔
     (a-k=0-(b-k) ∧ b-k=0-(a-k) ∧ x-k=v)) := by decide

-- Column one to column zero requires at least d-1 east steps.
-- The displaced row additionally needs d/2 south steps.
theorem rowCost (d h east south : Nat) (size : d=h+h) (pos : 0<h)
    (horiz : (east+1)%d=0) (vert : south%d=h) :
    d-1+h ≤ east+south := by
  have he : d ≤ east+1 := by
    by_cases ht : east+1<d
    · rw [Nat.mod_eq_of_lt ht] at horiz
      omega
    · omega
  have hs := Nat.mod_le south d
  omega

#print axioms support
#print axioms equal
#print axioms rejoin
#print axioms rowCost

end ThreeReversals
