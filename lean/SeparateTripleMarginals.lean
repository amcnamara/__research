import Mathlib.Data.Finset.Card

namespace SeparateTripleMarginals

theorem vacancy_gap {n u : ℕ} (s t : Finset ℕ)
    (a : s.card = n) (b : t.card = n) (k : (s ∩ t).card ≤ u) :
    2 * (n - u) ≤ (s \ t).card + (t \ s).card := by
  have h := Finset.card_sdiff_add_card_inter s t
  have j := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at j
  omega

theorem active_charge :
    ∀ h : ℕ, h ≤ 3 →
      (((3 + h + 2) % 3 = 0 ↔ h = 1) ∧
       ((3 + h + 1) % 5 = 0 ↔ h = 1)) := by
  intro h k
  omega

#print axioms vacancy_gap
#print axioms active_charge

end SeparateTripleMarginals
