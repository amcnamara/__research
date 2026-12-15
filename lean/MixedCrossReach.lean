import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MixedCrossReach

open Finset

/-- If no nonempty subset of at most six labels has zero sum, then the
singleton and triple sums in the affine hull are all distinct. The
ambient group has characteristic two. -/
theorem oddCount {ι A : Type*} [DecidableEq ι] [DecidableEq A]
    [AddCommGroup A] (labels : Finset ι) (tag : ι → A)
    (twice : ∀ a : A, a + a = 0)
    (six : ∀ U : Finset ι, U ⊆ labels → U.card ≤ 6 → (∑ i ∈ U, tag i) = 0 → U = ∅) :
    (((labels.powersetCard 1) ∪ (labels.powersetCard 3)).image
      (fun U => ∑ i ∈ U, tag i)).card = labels.card + labels.card.choose 3 := by
  have props {U : Finset ι} (hu : U ∈ labels.powersetCard 1 ∪ labels.powersetCard 3) :
      U ⊆ labels ∧ U.card ≤ 3 := by
    rcases mem_union.mp hu with h | h
    · have a := mem_powersetCard.mp h
      exact ⟨a.1, by rw [a.2]; decide⟩
    · have a := mem_powersetCard.mp h
      exact ⟨a.1, a.2.le⟩
  have dis : Disjoint (labels.powersetCard 1) (labels.powersetCard 3) := by
    refine disjoint_left.mpr ?_
    intro U h1 h3
    have a := (mem_powersetCard.mp h1).2
    have b := (mem_powersetCard.mp h3).2
    omega
  refine (card_image_iff.mpr ?_).trans ?_
  swap
  · rw [card_union_of_disjoint dis, card_powersetCard, card_powersetCard,
        Nat.choose_one_right]
  · intro U hU V hV same
    have left := props hU
    have right := props hV
    have cancel : (∑ i ∈ U \ V, tag i) = ∑ i ∈ V \ U, tag i :=
      sum_sdiff_eq_sum_sdiff_iff.mpr same
    have hdis : Disjoint (U \ V) (V \ U) := by
      exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    have empty : (U \ V) ∪ (V \ U) = ∅ := by
      apply six
      · exact union_subset (Subset.trans sdiff_subset left.1) (Subset.trans sdiff_subset right.1)
      · refine le_trans (card_union_le _ _) ?_
        exact Nat.add_le_add ((card_le_card sdiff_subset).trans left.2)
          ((card_le_card sdiff_subset).trans right.2)
      · rw [sum_union hdis, cancel, twice]
    have hl : U \ V = ∅ := eq_empty_iff_forall_not_mem.mpr fun i hi => by
      have mem := mem_union_left (V \ U) hi
      rw [empty] at mem
      exact not_mem_empty i mem
    have hr : V \ U = ∅ := eq_empty_iff_forall_not_mem.mpr fun i hi => by
      have mem := mem_union_right (U \ V) hi
      rw [empty] at mem
      exact not_mem_empty i mem
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hl) (sdiff_eq_empty_iff_subset.mp hr)

/-- A dimension-free reciprocal cubic suffices for summing over both widths. -/
theorem cubic (s : ℝ) (pos : 0 ≤ s) :
    s^3 ≤ 12*(s+s*(s-1)*(s-2)/6) := by
  nlinarith [mul_nonneg pos (sq_nonneg (s-3))]

/-- A single rectangle can cover a*b centers, but each center charges
    at least that many distinct points in its own hash mask hull.
    For s = 1,2 the direct integer bound is a*b ≤ s. -/
theorem rectangle (s a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 3 ≤ s)
    (covered : a+b ≤ s+1) :
    a*b ≤ s+s*(s-1)*(s-2)/6 := by
  have sq : (a+b)^2 ≤ (s+1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr covered) (show 0 ≤ s+1+(a+b) by linarith)]
  have aux : 0 ≤ (s-1)*(2*s-1)*(s-3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith [sq_nonneg (a-b)]

#print axioms oddCount
#print axioms cubic
#print axioms rectangle
end MixedCrossReach
