import Mathlib.Data.Finset.Card

/- Right scores have balanced coefficients and a minus sign. A chosen
positive subset D scores nonnegatively when at least half its elements
have negative coefficient. S names those eligible positions. -/
namespace OfferedPublicSign
open Finset
variable {I J : Type*} [DecidableEq I]

def works (U S : Finset I) (q : ℕ) : Prop :=
  ∃ D ⊆ U, q ≤ D.card ∧ D.card ≤ 2 * (D ∩ S).card

theorem threshold (U S : Finset I) (q : ℕ) :
    works U S q ↔ q ≤ U.card ∧ q ≤ 2 * (U ∩ S).card := by
  constructor
  · rintro ⟨D, sub, bound, ok⟩
    have h := card_le_card (inter_subset_inter sub (Subset.refl S))
    exact ⟨bound.trans (card_le_card sub), by omega⟩
  rintro ⟨room, limit⟩
  have room' := card_sdiff_add_card_inter U S
  obtain ⟨T, hT, size⟩ := exists_subset_card_eq
    (show q - (U ∩ S).card ≤ (U \ S).card by omega)
  have len := card_union_of_disjoint
    (Disjoint.mono_left hT (disjoint_sdiff_inter U S))
  have pay : U ∩ S ⊆ (T ∪ (U ∩ S)) ∩ S := by
    intro i hi
    exact mem_inter.mpr ⟨mem_union.mpr (.inr hi), (mem_inter.mp hi).2⟩
  have := card_le_card pay
  exact ⟨T ∪ (U ∩ S), union_subset (hT.trans sdiff_subset) inter_subset_left,
    by omega, by omega⟩

/-- X and Y are the two sets certified simultaneously. Every offered
left position needs ALL right targets. U is the positive support on a
complete right report. -/
def supported (U : Finset I) (S : J → Finset I) (q : ℕ)
    (X : Finset I) (Y : J → Prop) : Prop :=
  X ⊆ U ∧ (X.Nonempty → ∀ j, Y j) ∧ ∀ j, Y j → works X (S j) q

theorem maximal (U : Finset I) (S : J → Finset I) (q : ℕ)
    (bound : ∀ j, q ≤ U.card ∧ q ≤ 2 * (U ∩ S j).card) :
    supported U S q U (fun _ => True) :=
  ⟨Subset.refl _, fun _ _ => trivial, fun j _ => (threshold _ _ _).mpr (bound j)⟩

theorem collapse (U : Finset I) (S : J → Finset I) (q : ℕ)
    (j : J) (gap : 2 * (U ∩ S j).card < q)
    (X : Finset I) (Y : J → Prop) (h : supported U S q X Y) :
    X = ∅ ∧ ∀ i, ¬Y i := by
  have off : X = ∅ := by
    by_contra e
    have h' := ((threshold _ _ _).mp
      (h.2.2 j (h.2.1 (nonempty_iff_ne_empty.mpr e) j))).2
    have := card_le_card (inter_subset_inter h.1 (Subset.refl (S j)))
    omega
  refine ⟨off, fun i hi => ?_⟩
  have no := ((threshold _ _ _).mp (h.2.2 i hi)).1
  rw [off, card_empty] at no
  omega

#print axioms threshold
#print axioms maximal
#print axioms collapse
end OfferedPublicSign
