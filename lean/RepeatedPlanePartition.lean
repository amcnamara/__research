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

/-- With at most sixteen pins the only possible change is one full step
in a part containing every pin. A fresh ordinary part can pay that step. -/
theorem absorbSixteen (n t pos neg : ℕ)
    (low : 15 ≤ t) (high : t+15 ≤ n) (pins : pos+neg ≤ 16) :
    (pos ≤ t ∧ t+neg ≤ n) ∨
      (pos = 16 ∧ neg = 0 ∧ pos ≤ t+15 ∧ t+15 ≤ n) ∨
      (neg = 16 ∧ pos = 0 ∧ pos ≤ t-15 ∧ t-15+neg ≤ n) := by
  omega

theorem seventeenObstruct (t : ℕ) (pos : 16 ≤ t) (neg : t+1 ≤ 30) :
    t % 3 ≠ 0 ∨ t % 5 ≠ 0 := by
  omega

#print axioms absorbSixteen
#print axioms seventeenObstruct

end RepeatedPlanePartition
