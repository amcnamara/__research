import Mathlib.Tactic

namespace OneChargeForAnExtraParityCorner

-- A paid monomial leaves at most one free site in its extra scope.
-- A midpoint can instead fix just one of the last two free sites.
theorem strictCredit {I : Type} [DecidableEq I] (bad fixed next : Finset I)
    (extra : Finset (Finset I)) (grow : fixed ⊆ next)
    (hit : (∃ i ∈ bad, i ∉ fixed ∧ i ∈ next) ∨
           (∃ C ∈ extra, 1 < (C \ fixed).card ∧ (C \ next).card ≤ 1)) :
    (bad \ next).card + (extra.filter (fun C => 1 < (C \ next).card)).card <
    (bad \ fixed).card + (extra.filter (fun C => 1 < (C \ fixed).card)).card := by
  have shrinks (C : Finset I) : C \ next ⊆ C \ fixed := by
    intro x hx
    obtain ⟨cx,nx⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨cx,fun h => nx (grow h)⟩
  have sub : extra.filter (fun C => 1 < (C \ next).card) ⊆
      extra.filter (fun C => 1 < (C \ fixed).card) := by
    intro C h
    obtain ⟨hc,large⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hc,lt_of_lt_of_le large
      (Finset.card_le_card (shrinks C))⟩
  rcases hit with ⟨i,hb,old,now⟩ | ⟨C,hc,large,small⟩
  · refine Nat.add_lt_add_of_lt_of_le
      (Finset.card_lt_card ⟨shrinks bad,?_⟩) (Finset.card_le_card sub)
    intro rev
    exact (Finset.mem_sdiff.mp (rev (Finset.mem_sdiff.mpr ⟨hb,old⟩))).2 now
  · refine Nat.add_lt_add_of_le_of_lt (Finset.card_le_card (shrinks bad))
      (Finset.card_lt_card ⟨sub,?_⟩)
    intro rev
    exact (not_lt_of_ge small)
      (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨hc,large⟩))).2

#print axioms strictCredit

end OneChargeForAnExtraParityCorner
