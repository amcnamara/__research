import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Each old local space has a uniform evaluation norm. Subtract the
proper components and bound the determinant in the common normalization. -/

namespace DeterminantsOnClosedOldLetters
open Finset

theorem fixed {I : Type} (tags : Finset (Finset I)) (tr dim : Finset I → ℝ)
    [DecidableEq I]
    (localSum : ∀ g ∈ tags, ∑ h ∈ tags.filter (· ⊆ g), tr h =
                            ∑ h ∈ tags.filter (· ⊆ g), dim h) :
    ∀ g ∈ tags, tr g = dim g := by
  classical
  by_contra! fail
  obtain ⟨g,hg,hf⟩ := fail
  let bad := tags.filter (fun h => tr h ≠ dim h)
  have gb : g ∈ bad := mem_filter.mpr ⟨hg,hf⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image bad card ⟨g,gb⟩
  obtain ⟨mem,ne⟩ := mem_filter.mp hj
  have h : ∑ k ∈ tags.filter (· ⊆ j), (tr k - dim k) = 0 := by
    rw [sum_sub_distrib,localSum j mem,sub_self]
  have self : j ∈ tags.filter (· ⊆ j) := mem_filter.mpr ⟨mem,Subset.rfl⟩
  rw [sum_eq_single_of_mem j self] at h
  · exact ne (sub_eq_zero.mp h)
  intro k hk kn
  apply sub_eq_zero.mpr
  by_contra mismatch
  obtain ⟨kt,ks⟩ := mem_filter.mp hk
  have less : k.card < j.card := card_lt_card ⟨ks,fun jk => kn (Subset.antisymm ks jk)⟩
  exact (not_lt.mpr (hmin k (mem_filter.mpr ⟨kt,mismatch⟩))) less

theorem bound {I : Type} [Fintype I] (d : I → ℝ) (pos : ∀ i, 0 ≤ d i)
    (tr : ∑ i, d i = Fintype.card I) (i : I) :
    (∏ j, d j) ≤ d i * Real.exp (1-d i) := by
  classical
  have shift : ∑ j ∈ univ.erase i, (d j-1) = 1-d i := by
    have all : ∑ j, (d j-1) = 0 := by simp [sum_sub_distrib,tr]
    rw [← add_sum_erase _ _ (mem_univ i)] at all
    linarith
  rw [← mul_prod_erase _ _ (mem_univ i),← shift,Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (pos i)
  exact prod_le_prod (fun j _ => pos j) (fun j _ => by linarith [Real.add_one_le_exp (d j-1)])

theorem tight (x : ℝ) (ne : x ≠ 1) : x * Real.exp (1-x) < 1 := by
  have e := Real.add_one_lt_exp (sub_ne_zero.mpr ne)
  have h : x < Real.exp (x-1) := by linarith
  have q := mul_lt_mul_of_pos_right h (Real.exp_pos (1-x))
  rw [← Real.exp_add,show x-1+(1-x)=0 by ring,Real.exp_zero] at q
  exact q

#print axioms fixed
#print axioms bound
#print axioms tight
end DeterminantsOnClosedOldLetters
