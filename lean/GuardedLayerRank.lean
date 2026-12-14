import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace GuardedLayerRank
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The failed insertion of each omitted column witnesses a violated rank
inequality. Even nonintegral Bernoulli weights buy the whole omitted span. -/
theorem omitted (R : Finset ι → ℕ) (p : ι → ℝ) (S T : Finset ι)
    (zero : R ∅ = 0)
    (mono : ∀ {U V}, U ⊆ V → R U ≤ R V)
    (sub : ∀ U V, R (U ∪ V) + R (U ∩ V) ≤ R U + R V)
    (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1/2)
    (ok : ∀ U ⊆ S, (∑ i ∈ U, p i) ≤ R U)
    (fail : ∀ i ∈ T, ∃ B ⊆ S, (R (insert i B) : ℝ) < (∑ j ∈ B, p j) + p i) :
    (R T : ℝ) ≤ 2 * ∑ i ∈ S, p i := by
  obtain ⟨U, hu, opt⟩ := S.powerset.exists_max_image
    (fun V => 2 * (∑ i ∈ V, p i) - (R V : ℝ)) ⟨∅, mem_powerset.mpr (empty_subset S)⟩
  have us := mem_powerset.mp hu
  have base := opt ∅ (mem_powerset.mpr (empty_subset S))
  simp only [sum_empty, zero, Nat.cast_zero] at base
  have total := sum_le_sum_of_subset_of_nonneg us (fun i _ _ => lo i)
  have bound : (R U : ℝ) ≤ 2 * ∑ i ∈ S, p i := by linarith
  have spans : ∀ i ∈ T, R (insert i U) ≤ R U := by
    intro i hiT
    obtain ⟨B, bs, bad⟩ := fail i hiT
    have best := opt (U ∪ B) (mem_powerset.mpr (union_subset us bs))
    have overlap := ok (U ∩ B) ((inter_subset_left).trans us)
    have sums := sum_union_inter (s₁ := U) (s₂ := B) (f := p)
    let W := U ∪ insert i B
    have h1 : R (U ∪ B) ≤ R W :=
      mono (union_subset_union (Subset.refl U) (subset_insert i B))
    have h2 : R (U ∩ B) ≤ R (U ∩ insert i B) :=
      mono (inter_subset_inter (Subset.refl U) (subset_insert i B))
    have h3 : (R W : ℝ) + R (U ∩ B) ≤ R U + (R (insert i B) : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.add_le_add_left h2 _) (sub U (insert i B)))
    have h4 : (R (U ∪ B) : ℝ) ≤ R W := by exact_mod_cast h1
    have h5 : (R W : ℝ) < R U + 1 := by linarith [hi i]
    have h6 : R W < R U + 1 := by exact_mod_cast h5
    exact le_trans (mono (insert_subset (mem_union_right U (mem_insert_self i B))
      (subset_union_left (s₂ := insert i B)))) (Nat.le_of_lt_succ h6)
  have all : R (U ∪ T) ≤ R U := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i V _ ih =>
      have hv := ih (fun j h => fail j (mem_insert_of_mem h))
        (fun j h => spans j (mem_insert_of_mem h))
      have hi' := spans i (mem_insert_self i V)
      have hh := sub (U ∪ V) (insert i U)
      have hc : R U ≤ R ((U ∪ V) ∩ insert i U) :=
        mono (subset_inter subset_union_left (subset_insert i U))
      have hm : R (U ∪ insert i V) ≤ R ((U ∪ V) ∪ insert i U) := by
        apply mono
        intro j hj
        simp only [mem_union, mem_insert] at hj ⊢
        tauto
      omega
  have rt := Nat.le_trans (mono (subset_union_right (s₁ := U) (s₂ := T))) all
  exact le_trans (Nat.cast_le.mpr rt) bound

#print axioms omitted
end GuardedLayerRank
