import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
One verified preimage per successful tag is enough. The inverter can
return a seed outside the clipped set and use arbitrary tie breaking.
-/
namespace FrozenSampler
open Finset

variable {X C T : Type} [Fintype X] [Fintype C] [Fintype T]
    [DecidableEq X] [DecidableEq C] [DecidableEq T]

def buckets (cell : X → C) (tag : X → T) (back : C → T → X) (c : C) : Finset T :=
  univ.filter fun t => cell (back c t) = c ∧ tag (back c t) = t

def failed (cell : X → C) (tag : X → T) (back : C → T → X) : Finset X :=
  univ.filter fun x => tag x ∉ buckets cell tag back (cell x)

def collided (cell : X → C) (tag : X → T) (s : Finset X) : Finset X :=
  s.filter fun x => ∃ y ∈ s, x ≠ y ∧ cell x = cell y ∧ tag x = tag y

theorem countTags (cell : X → C) (tag : X → T) (back : C → T → X)
    (s : Finset X) (k : ℕ)
    (clipped : ∀ c, (s.filter fun x => cell x = c).card =
      min k (univ.filter fun x => cell x = c).card) :
    ∑ c, min k (univ.filter fun x => cell x = c).card ≤
      (∑ c, min k (buckets cell tag back c).card) +
      (failed cell tag back).card + (collided cell tag s).card := by
  let bad := failed cell tag back ∪ collided cell tag s
  let keep := s \ bad
  have paid (x : X) (hx : x ∈ keep) : tag x ∈ buckets cell tag back (cell x) := by
    by_contra hf
    exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hf⟩))
  have each (c : C) : (keep.filter fun x => cell x = c).card ≤
      min k (buckets cell tag back c).card := by
    refine le_min ?_ ?_
    · have hs : keep ⊆ s := sdiff_subset
      exact (card_le_card (filter_subset_filter _ hs)).trans
        ((clipped c).le.trans (min_le_left _ _))
    · refine card_le_card_of_injOn tag ?_ ?_
      · intro x hx
        obtain ⟨hk, rfl⟩ := mem_filter.mp hx
        exact paid x hk
      · intro x hx y hy ht
        obtain ⟨hk, hxc⟩ := mem_filter.mp hx
        obtain ⟨hl, hyc⟩ := mem_filter.mp hy
        obtain ⟨hs, hbad⟩ := mem_sdiff.mp hk
        by_contra ne
        exact hbad (mem_union_right _ (mem_filter.mpr ⟨hs, y, (mem_sdiff.mp hl).1,
          ne, hxc.trans hyc.symm, ht⟩))
  have fiber (a : Finset X) : a.card = ∑ c, (a.filter fun x => cell x = c).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hs : s.card = ∑ c, min k (univ.filter fun x => cell x = c).card :=
    (fiber s).trans (sum_congr rfl fun c _ => clipped c)
  have hk := (fiber keep).le.trans (sum_le_sum (s := univ) fun c _ => each c)
  have sub : s ⊆ keep ∪ bad := by
    intro x hx
    by_cases h : x ∈ bad
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  have pay := (card_le_card sub).trans (card_union_le _ _)
  have hbad : bad.card ≤ (failed cell tag back).card + (collided cell tag s).card :=
    card_union_le _ _
  omega

omit [Fintype X] [Fintype C] [Fintype T] in
theorem someTag {H : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (cell : X → C) (h : H → X → T) (s : Finset X) (k b : ℕ)
    (cap : ∀ c, (s.filter fun x => cell x = c).card ≤ k)
    (pair : ∀ x y, x ≠ y →
      b * (univ.filter fun a => h a x = h a y).card ≤ Fintype.card H) :
    ∃ a, b * (collided cell (h a) s).card ≤ k * s.card := by
  let same := fun (x : X) (a : H) => ∃ y ∈ s, x ≠ y ∧ cell x = cell y ∧ h a x = h a y
  have each (x : X) : b * (univ.filter (same x)).card ≤ k * Fintype.card H := by
    let near := s.filter fun y => x ≠ y ∧ cell x = cell y
    let tagSet := fun y => univ.filter fun a => h a x = h a y
    have small : near.card ≤ k := by
      apply le_trans _ (cap (cell x))
      apply card_le_card
      intro y hy
      obtain ⟨hs, _, hc⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hs, hc.symm⟩
    have sub : univ.filter (same x) ⊆ near.biUnion tagSet := by
      intro a ha
      obtain ⟨_, y, hs, ne, he, ht⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hs, ne, he⟩, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
    calc
      _ ≤ b * ∑ y ∈ near, (tagSet y).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ y ∈ near, b * (tagSet y).card := mul_sum _ _ _
      _ ≤ ∑ _ ∈ near, Fintype.card H :=
        sum_le_sum fun y hy => pair x y (mem_filter.mp hy).2.1
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card H) small
  have count : ∑ a, (collided cell (h a) s).card =
      ∑ x ∈ s, (univ.filter (same x)).card := by
    calc
      _ = ∑ a, ∑ x ∈ s, if same x a then 1 else (0 : ℕ) := by
        refine sum_congr rfl fun a _ => ?_
        simp [sum_boole, same, collided]
      _ = _ := by rw [sum_comm]; simp [sum_boole]
  by_contra no
  have lo : (∑ _a : H, k * s.card) <
      ∑ a, b * (collided cell (h a) s).card :=
    sum_lt_sum_of_nonempty univ_nonempty fun a _ =>
      Nat.lt_of_not_ge (fun ok => no ⟨a, ok⟩)
  rw [← mul_sum _ _ b, count, mul_sum] at lo
  have hi := lo.trans_le (sum_le_sum fun x _ => each x)
  simp [mul_comm, mul_left_comm, mul_assoc] at hi

#print axioms someTag
#print axioms countTags
end FrozenSampler
