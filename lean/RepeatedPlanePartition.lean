import Mathlib.Data.Finset.Card

namespace RepeatedPlanePartition

/-- After conditioning on the other modules and moving constant terms
across the identity, every admissible cover exhausts the line. -/
theorem fiveParts {Ω : Type} [DecidableEq Ω] (x p q s : Finset Ω) (m : ℕ)
    (hx : x.card = 5 * m) (hp : p.card ≤ m) (hq : q.card ≤ m)
    (hs : s.card ≤ m ∨ s.card = 3 * m ∨ 10 * m ≤ s.card)
    (hcover : x ⊆ p ∪ q ∪ s) (hrev : s ⊆ x ∪ p ∪ q) :
    p.card = m ∧ q.card = m ∧ s.card = 3 * m ∧ x = p ∪ q ∪ s := by
  have cover := Finset.card_le_card hcover
  have rev := Finset.card_le_card hrev
  have pq := Finset.card_union_le p q
  have pqs := Finset.card_union_le (p ∪ q) s
  have xp := Finset.card_union_le x p
  have xpq := Finset.card_union_le (x ∪ p) q
  refine ⟨by omega, by omega, by omega, Finset.eq_of_subset_of_card_le hcover ?_⟩
  omega

#print axioms fiveParts

end RepeatedPlanePartition
