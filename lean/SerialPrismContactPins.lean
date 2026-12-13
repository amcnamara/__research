import SixUsePrismDeficit
import SerialPrismPoolMoves

namespace SerialPrismContactPins
open Finset SixUsePrismDeficit

variable {ι : Type*} [DecidableEq ι]

/-- A nonempty set of prescribed pool choices loses at most one bit
per vertex in the union of their closed neighborhoods. -/
theorem repair (C : ι → Finset ι) (U T J : Finset ι)
    (self : ∀ x ∈ U, x ∈ C x)
    (sym : ∀ x ∈ U, ∀ y ∈ U, x ∈ C y → y ∈ C x)
    (deg : ∀ x ∈ U, (C x).card ≤ 6)
    (usable : T ⊆ U) (witness : J ∈ moves C U) :
    (moves C U).card ≤
      ((moves C U).filter (fun s => s ∩ T = J ∩ T)).card * 2^(6*T.card) := by
  let D := T.biUnion C
  have big : T ⊆ D := fun x hx => mem_biUnion.mpr ⟨x,hx,self x (usable hx)⟩
  have small : D.card ≤ 6*T.card :=
    SerialPrismPoolMoves.capacity T D C 6 (fun _ h => h) (fun i hi => deg i (usable hi))
  let f (S : Finset ι) := ((S \ D) ∪ (J ∩ T), S ∩ D)
  let A := (moves C U).filter (fun s => s ∩ T = J ∩ T)
  have bd : (moves C U).card ≤ (A ×ˢ D.powerset).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hs
      obtain ⟨su,si⟩ := mem_filter.mp hs
      obtain ⟨ju,ji⟩ := mem_filter.mp witness
      have hit (x y : ι) (hx : x ∈ S \ D) (hy : y ∈ J ∩ T) (h : x ∈ C y) : False :=
        (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨y,(mem_inter.mp hy).2,h⟩)
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩,
        mem_powerset.mpr (inter_subset_right ..)⟩
      · exact mem_powerset.mpr (union_subset
          (Subset.trans sdiff_subset (mem_powerset.mp su))
          (Subset.trans (inter_subset_left ..) (mem_powerset.mp ju)))
      · intro x hx y hy h
        rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
        · exact si x (mem_sdiff.mp a).1 y (mem_sdiff.mp b).1 h
        · exact (hit x y a b (sym y (usable (mem_inter.mp b).2) x
            (mem_powerset.mp su (mem_sdiff.mp a).1) h)).elim
        · exact (hit y x b a h).elim
        · exact ji x (mem_inter.mp a).1 y (mem_inter.mp b).1 h
      · ext x
        simp only [f,mem_union,mem_sdiff,mem_inter]
        exact ⟨fun h => h.1.elim (fun a => (a.2 (big h.2)).elim) id,fun h => ⟨.inr h,h.2⟩⟩
    · intro S _ R _ h
      ext x
      by_cases hx : x ∈ D
      · simpa [f,hx] using (show x ∈ (f S).2 ↔ x ∈ (f R).2 by rw [h])
      · have no : x ∉ T := fun a => hx (big a)
        simpa [f,hx,no] using (show x ∈ (f S).1 ↔ x ∈ (f R).1 by rw [h])
  rw [card_product,card_powerset] at bd
  exact bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small))

#print axioms repair
end SerialPrismContactPins
