import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Simultaneous robustness of a vote rule and the support cost of public
conflicts. The hypergraph measure theorem and the policy construction are
separate from these finite implications. -/

namespace PublicVoteIntersection

open Finset

variable {I Q : Type} [DecidableEq I]

def robust (f : (I → Bool) → Bool) (t : ℕ) (R : Finset I) : Prop :=
  ∀ x : I → Bool, t < (R.filter (fun i => x i = f x)).card

theorem common {f : (I → Bool) → Bool} {t : ℕ} {A B : Finset I}
    (a : robust f t A) (b : robust f t B) : 2*t < (A ∩ B).card := by
  by_contra! h
  obtain ⟨D, sub, sz⟩ := exists_subset_card_eq (min_le_right t (A ∩ B).card)
  let x : I → Bool := fun i => decide (i ∈ A ∧ i ∉ D)
  cases fx : f x with
  | false =>
    have ha : A.filter (fun i => x i = f x) ⊆ D := by
      intro i hi
      obtain ⟨hi, eq⟩ := mem_filter.mp hi
      rw [fx] at eq
      simpa [x, hi] using eq
    have := (a x).trans_le (card_le_card ha)
    omega
  | true =>
    have hb : B.filter (fun i => x i = f x) ⊆ (A ∩ B) \ D := by
      intro i hi
      obtain ⟨hi, eq⟩ := mem_filter.mp hi
      rw [fx] at eq
      have hc : i ∈ A ∧ i ∉ D := by simpa [x] using eq
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hc.1, hi⟩, hc.2⟩
    have := (b x).trans_le (card_le_card hb)
    have := card_sdiff_add_card_eq_card sub
    omega

theorem support (t : ℕ) (U : Finset I) (C : Finset Q)
    (reply : I → Q → Bool) (label : Q → Bool)
    (rare : ∀ q ∈ C, (U.filter (fun i => reply i q ≠ label q)).card ≤ t)
    (collision : ∀ i ∈ U, ∃ u ∈ C, ∃ v ∈ C,
        label u ≠ label v ∧ reply i u = reply i v) :
    U.card ≤ C.card*t := by
  let E := fun q => U.filter (fun i => reply i q ≠ label q)
  have sub : U ⊆ C.biUnion E := by
    intro i hi
    obtain ⟨u, hu, v, hv, diff, same⟩ := collision i hi
    by_cases h : reply i u = label u
    · have wrong : reply i v ≠ label v := fun hh => diff (h.symm.trans (same.trans hh))
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hi, wrong⟩⟩
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hi, h⟩⟩
  calc
    _ ≤ (C.biUnion E).card := card_le_card sub
    _ ≤ ∑ q ∈ C, (E q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ C, t := sum_le_sum rare
    _ = _ := by simp

#print axioms common
#print axioms support

end PublicVoteIntersection
