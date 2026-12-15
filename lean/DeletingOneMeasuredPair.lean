import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- An adaptive step may choose any shattered pair, and need only avoid
   its unique viable pattern, if there is one. Sparse residual pair graphs
   give a small terminal family. -/
open Finset
namespace DeletingOneMeasuredPair

variable {α : Type} [DecidableEq α]

def drop (A : Finset (Finset α)) (s t : Finset α) :=
  A.filter fun x => s ∩ x ≠ t

theorem step {A : Finset (Finset α)} {s t : Finset α}
    (full : A.Shatters s) (pattern : t ⊆ s) (good : Finset α → Prop)
    (live : ∃ x ∈ A, good x)
    (avoid : ∀ x ∈ A, good x → (∀ y ∈ A, good y → s ∩ y = s ∩ x) →
      s ∩ x ≠ t) :
    (∃ y ∈ drop A s t, good y) ∧ ¬ (drop A s t).Shatters s ∧
      (drop A s t).shatterer ⊂ A.shatterer := by
  have lost : ¬ (drop A s t).Shatters s := by
    intro h
    obtain ⟨x,hx,hxt⟩ := h pattern
    exact (mem_filter.mp hx).2 hxt
  refine ⟨?_,lost,shatterer_mono (filter_subset _ A),?_⟩
  · by_contra! fail
    have same (x : Finset α) (hx : x ∈ A) (g : good x) : s ∩ x = t := by
      by_contra ne
      exact fail x (mem_filter.mpr ⟨hx,ne⟩) g
    obtain ⟨x,hx,g⟩ := live
    exact avoid x hx g (fun y hy gy => (same y hy gy).trans (same x hx g).symm) (same x hx g)
  · exact fun h => lost (mem_shatterer.mp (h (mem_shatterer.mpr full)))

theorem calls [Fintype α] {n : ℕ} (pairs : Fin n → Finset α)
    (size : ∀ i, (pairs i).card = 2) (fresh : Function.Injective pairs) :
    n ≤ (Fintype.card α).choose 2 := by
  have h : univ.image pairs ⊆ powersetCard 2 (univ : Finset α) := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _,size i⟩
  simpa [card_image_of_injective _ fresh, card_powersetCard] using card_le_card h

theorem terminal [Fintype α] (A : Finset (Finset α)) (later : α → Finset α)
    (d : ℕ) (width : ∀ i, (later i).card ≤ d)
    (first : ∀ s, A.Shatters s → s.Nonempty → ∃ i ∈ s, s.erase i ⊆ later i) :
    A.card ≤ 1 + Fintype.card α * 2^d := by
  let around (i : α) := (later i).powerset.image (insert i)
  have cover : A.shatterer ⊆ insert ∅ (univ.biUnion around) := by
    intro s hs
    by_cases h : s = ∅
    · exact mem_insert.mpr (.inl h)
    obtain ⟨i,hi,hsub⟩ := first s (mem_shatterer.mp hs) (nonempty_iff_ne_empty.mpr h)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i, mem_univ _,
      mem_image.mpr ⟨s.erase i,mem_powerset.mpr hsub,insert_erase hi⟩⟩))
  have bound (i : α) : (around i).card ≤ 2^d := by
    apply card_image_le.trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (width i)
  calc
    A.card ≤ A.shatterer.card := card_le_card_shatterer A
    _ ≤ (insert ∅ (univ.biUnion around)).card := card_le_card cover
    _ ≤ (univ.biUnion around).card + 1 := card_insert_le _ _
    _ ≤ (∑ i, (around i).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ ≤ (∑ _ : α, 2^d) + 1 := Nat.add_le_add_right (sum_le_sum fun i _ => bound i) _
    _ = 1 + Fintype.card α * 2^d := by simp [Nat.add_comm]

#print axioms step
#print axioms calls
#print axioms terminal
end DeletingOneMeasuredPair
