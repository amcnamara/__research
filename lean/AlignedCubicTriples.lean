import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Prod

namespace AlignedCubicTriples
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Count triples off the exceptional directions. D may be the entire
    shared gap image. Bad x lists exceptional neighbors inside S. -/
theorem bound (S D : Finset G) (bad : G → Finset G) (L : ℕ)
    (small : ∀ x ∈ S, (bad x).card ≤ L)
    (diff : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ D)
    (common : ∀ u ∈ D, ∀ v ∈ D,
      (S.filter fun x => u+x ∈ S ∧ u+x ∉ bad x ∧ v+x ∈ S ∧
        v+x ≠ x ∧ v+x ≠ u+x).card ≤ 4) :
    S.card * (S.card - L) * (S.card - 2) ≤ 4 * D.card ^ 2 := by
  let R (x : G) (w : G × G) : Prop :=
    w.1+x ∈ S ∧ w.1+x ∉ bad x ∧ w.2+x ∈ S ∧
    w.2+x ≠ x ∧ w.2+x ≠ w.1+x
  haveI : ∀ x w, Decidable (R x w) := fun x w => by unfold R; infer_instance
  rw [mul_assoc, sq, mul_comm 4, ← card_product]
  refine card_mul_le_card_mul R (fun x hx => ?_) (fun w hw => ?_)
  · let A := (D ×ˢ D).bipartiteAbove R x
    have ns : S.card - L ≤ (S \ bad x).card :=
      le_trans (Nat.sub_le_sub_left (small x hx) S.card) (le_card_sdiff _ _)
    refine le_trans (Nat.mul_le_mul_right _ ns) ?_
    suffices (S \ bad x).card * (S.card - 2) ≤ A.card * 1 by simpa using this
    refine card_mul_le_card_mul (fun y w => w.1 + x = y)
      (fun y hy => ?_) (fun w _ => ?_)
    · obtain ⟨hys, hyb⟩ := mem_sdiff.mp hy
      refine le_trans (b := (S \ {x,y}).card) ?_ ?_
      · exact le_trans (Nat.sub_le_sub_left card_le_two S.card) (le_card_sdiff _ _)
      refine card_le_card_of_injOn (fun z => (y-x,z-x)) (fun z hz => ?_) ?_
      · have hz' : z ∈ S ∧ z ≠ x ∧ z ≠ y := by simpa using hz
        simp [bipartiteAbove, A, R, diff x hx y hys, diff x hx z hz'.1,
          hys, hyb, hz'.1, hz'.2.1, hz'.2.2, sub_ne_zero.mpr hz'.2.1]
      intro z _ z' _ he
      have h : z - x = z' - x := congrArg Prod.snd he
      exact sub_left_inj.mp h
    · rw [← card_singleton (w.1 + x)]
      apply card_le_card
      intro y hy
      exact mem_singleton.mpr (mem_filter.mp hy).2.symm
  · obtain ⟨hu,hv⟩ := mem_product.mp hw
    simpa [bipartiteBelow, R] using common w.1 hu w.2 hv

#print axioms bound
end AlignedCubicTriples
