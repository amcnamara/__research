import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.Linarith

open Finset
open scoped Combinatorics.Additive Pointwise

namespace RetainedAffinePlanes

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def proper (s : Finset G) : Finset ((G × G) × G × G) :=
  ((s ×ˢ s) ×ˢ (s ×ˢ s)).filter fun ((a,b),c,d) =>
    a+b=c+d ∧ a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

theorem repeated (self : ∀ x : G, x+x=0) (s : Finset G) :
    E[s] ≤ (proper s).card + 3 * s.card^2 := by
  rw [addEnergy_eq_card_filter]
  let d₁ := (s ×ˢ s).image (fun (a,b) => ((a,a),(b,b)))
  let d₂ := (s ×ˢ s).image (fun x => (x,x))
  let d₃ := (s ×ˢ s).image (fun (a,b) => ((a,b),(b,a)))
  have hsub : ((s ×ˢ s) ×ˢ s ×ˢ s).filter (fun ((a,b),c,d) => a+b=c+d)
      ⊆ proper s ∪ (d₁ ∪ d₂ ∪ d₃) := by
    rintro ⟨⟨a,b⟩, c,d⟩ h
    simp only [mem_filter, mem_product] at h
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩ := h
    by_cases ab : a=b
    · subst b
      have cd : c=d := add_left_cancel ((self c).trans ((self a).symm.trans he))
      subst d
      exact mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩)))
    by_cases ac : a=c
    · subst c
      have bd : b=d := add_left_cancel he
      subst d
      exact mem_union_right _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)))
    by_cases ad : a=d
    · subst d
      have bc : b=c := add_left_cancel (he.trans (add_comm c a))
      subst c
      exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
    apply mem_union_left
    simp only [proper, mem_filter, mem_product]
    refine ⟨⟨⟨ha,hb⟩,hc,hd⟩,he,ab,ac,ad,?_,?_,?_⟩
    · rintro rfl
      exact ad (add_right_cancel (he.trans (add_comm _ _)))
    · rintro rfl
      exact ac (add_right_cancel he)
    · rintro rfl
      exact ab (add_right_cancel (he.trans ((self _).trans (self _).symm)))
  have h₁ : d₁.card ≤ s.card^2 := card_image_le.trans_eq (by rw [card_product,sq])
  have h₂ : d₂.card ≤ s.card^2 := card_image_le.trans_eq (by rw [card_product,sq])
  have h₃ : d₃.card ≤ s.card^2 := card_image_le.trans_eq (by rw [card_product,sq])
  refine (card_le_card hsub).trans ?_
  linarith [card_union_le (proper s) (d₁ ∪ d₂ ∪ d₃),
    card_union_le (d₁ ∪ d₂) d₃, card_union_le d₁ d₂]

theorem planeCount [Fintype G] (self : ∀ x : G, x+x=0) (s : Finset G) :
    s.card^2 * s.card^2 ≤ Fintype.card G * ((proper s).card + 3 * s.card^2) :=
  (le_card_add_mul_addEnergy s s).trans
    (Nat.mul_le_mul (card_le_univ _) (repeated self s))

#print axioms repeated
#print axioms planeCount
end RetainedAffinePlanes
