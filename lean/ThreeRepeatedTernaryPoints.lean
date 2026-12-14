import Mathlib.Data.Finset.Card

namespace ThreeRepeatedTernaryPoints

/-- Fix the flows on all packets except the chosen one. A term outside
    the packet becomes constant. Move it to the tag side. -/
theorem line {Ω : Type} [DecidableEq Ω] (x p q r : Finset Ω)
    (flip : Bool) (m : ℕ) (positive : 0 < m)
    (size : x.card = if flip then 6*m else 3*m)
    (hp : p.card ≤ m) (hq : q.card ≤ m) (hr : r.card ≤ m)
    (cover : x ⊆ p ∪ q ∪ r) :
    flip = false ∧ p.card = m ∧ q.card = m ∧ r.card = m ∧
    x = p ∪ q ∪ r ∧ Disjoint p q ∧ Disjoint (p ∪ q) r := by
  have lower := Finset.card_le_card cover
  have pq := Finset.card_union_le p q
  have all := Finset.card_union_le (p ∪ q) r
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte] at size
    exact ⟨rfl,by omega,by omega,by omega,
      Finset.eq_of_subset_of_card_le cover (by omega),
      Finset.card_union_eq_card_add_card.mp (by omega),
      Finset.card_union_eq_card_add_card.mp (by omega)⟩
  · simp only [↓reduceIte] at size
    omega

#print axioms line
end ThreeRepeatedTernaryPoints
