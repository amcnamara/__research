import SixUsePrismDeficit

namespace MergedPrismSignals
open Finset SixUsePrismDeficit

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq β]

/-- A pattern occurs exactly when it still works with every untested
switch cleared. A tested vertex may be ineligible at this particular core. -/
theorem clear (C : ι → Finset ι) (U T A : Finset ι) :
    A ∈ moves C (U ∩ T) ↔ ∃ S ∈ moves C U, S ∩ T = A := by
  constructor
  · intro h
    obtain ⟨sub,ind⟩ := mem_filter.mp h
    have hs := mem_powerset.mp sub
    refine ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hs
      (inter_subset_left ..)),ind⟩, ?_⟩
    exact inter_eq_left.mpr (Subset.trans hs (inter_subset_right ..))
  · rintro ⟨S,h,rfl⟩
    obtain ⟨sub,ind⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro v hv
      exact mem_inter.mpr ⟨mem_powerset.mp sub (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
    · intro i hi j hj
      exact ind i (mem_inter.mp hi).1 j (mem_inter.mp hj).1

/-- Count the original lock and pool words by the observed signature.
Only equality of the two local signals is tested by the application. -/
theorem weight (C : ι → Finset ι) (U T : Finset ι) (L : Finset α)
    (f : α → β) (P : β → Finset ι → Prop) [∀ b S, Decidable (P b S)] :
    ((L ×ˢ moves C U).filter (fun w => P (f w.1) (w.2 ∩ T))).card =
      ∑ z ∈ (L.image f ×ˢ moves C (U ∩ T)).filter (fun z => P z.1 z.2),
        (L.filter (fun l => f l = z.1)).card *
        ((moves C U).filter (fun S => S ∩ T = z.2)).card := by
  let signal (w : α × Finset ι) := (f w.1, w.2 ∩ T)
  let pairs := (L ×ˢ moves C U).filter (fun w => P (f w.1) (w.2 ∩ T))
  let keys := (L.image f ×ˢ moves C (U ∩ T)).filter (fun z => P z.1 z.2)
  have h : Set.MapsTo signal (↑pairs) (↑keys) := by
    intro w hw
    obtain ⟨hl,hp⟩ := mem_filter.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hl
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f ha,
      (clear C U T _).mpr ⟨_,hb,rfl⟩⟩,hp⟩
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  rintro ⟨u,A⟩ hz
  have ok := (mem_filter.mp hz).2
  rw [← card_product]
  congr 1
  ext w
  simp only [pairs,mem_filter,mem_product,signal,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,_⟩,hx,hy⟩
    exact ⟨⟨ha,hx⟩,hb,hy⟩
  · rintro ⟨⟨ha,hx⟩,hb,hy⟩
    exact ⟨⟨⟨ha,hb⟩,by rw [hx,hy]; exact ok⟩,hx,hy⟩

#print axioms clear
#print axioms weight

end MergedPrismSignals
