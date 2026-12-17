import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Keep whole cells. An accurate sampling event itself need not be
   rectangular, even in a fixed state transcript. -/
namespace SampledReads
open Finset

variable {I : Type*} [Fintype I]

structure Visits (I : Type*) where
  own : I → ℕ
  other : I → ℕ
  rest : I → ℕ

def privateTo (x : Visits I) (i : I) : Prop :=
  x.other i = 0 ∧ x.rest i = 0

def exception (x : Visits I) (l : ℕ) (i : I) : Prop :=
  (privateTo x i ∧ x.own i ≠ l) ∨
  (x.rest i = 0 ∧ x.own i = l ∧ x.other i ≠ 0)

omit [Fintype I] in
theorem changed (x y : Visits I) (l : ℕ) (i : I)
    (own : x.own i = y.own i) (rest : x.rest i = y.rest i)
    (h : privateTo x i) (h' : ¬ privateTo y i) :
    exception x l i ∨ exception y l i := by
  by_cases u : x.own i = l
  · have r : y.rest i = 0 := rest.symm.trans h.2
    exact Or.inr (Or.inr ⟨r, own.symm.trans u, fun e => h' ⟨e,r⟩⟩)
  · exact Or.inl (Or.inl ⟨h,u⟩)

open scoped Classical in
theorem diameter (x y : Visits I) (l : ℕ)
    (own : x.own = y.own) (rest : x.rest = y.rest) :
    #{i | ¬ (privateTo x i ↔ privateTo y i)} ≤
        #{i | exception x l i} + #{i | exception y l i} := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  have h := (mem_filter.mp hi).2
  rw [mem_union, mem_filter, mem_filter]
  have e := congrFun own i
  have r := congrFun rest i
  have hx : exception x l i ∨ exception y l i := by
    by_cases a : privateTo x i
    · exact changed _ _ _ _ e r a (fun b => h (iff_of_true a b))
    · by_cases b : privateTo y i
      · exact (changed _ _ _ _ e.symm r.symm b a).symm
      · exact False.elim (h (iff_of_false a b))
  exact hx.imp (fun j => ⟨mem_univ _, j⟩) (fun j => ⟨mem_univ _, j⟩)

variable {S X C : Type*} [Fintype S] [Fintype X] [Fintype C] [DecidableEq C]

/-- `cell s x` includes the boundary states, the sampled incidences,
    the two feet and the values outside them. The fee on a sparse
    touched cell can pay for its entire size. -/
theorem wholeCells (f : X → ℝ) (cell : S → X → C)
    (ok : S → X → Bool) (fee : S → C → ℝ)
    (η : ℝ) (hη : 0 ≤ η) (cost : ∀ s c, 0 ≤ fee s c)
    (hf : ∀ x, |f x| ≤ 1)
    (dense : ∀ s c, (∃ x, cell s x = c ∧ ok s x = true) →
       |∑ x ∈ univ.filter (fun x => cell s x = c), f x| ≤
       (∑ _x ∈ univ.filter (fun x => cell s x = c), η) + fee s c) :
    (Fintype.card S : ℝ) * |∑ x, f x| ≤
     (Fintype.card S : ℝ) * ((Fintype.card X : ℝ) * η) +
       (∑ s, ∑ c, fee s c) +
       ∑ x, ∑ s, if ok s x then (0 : ℝ) else 1 := by
  let err (s : S) (x : X) := if ok s x then (0 : ℝ) else 1
  have each (s : S) (c : C) :
      |∑ x ∈ univ.filter (fun x => cell s x = c), f x| ≤
       (∑ _x ∈ univ.filter (fun x => cell s x = c), η) + fee s c +
       ∑ x ∈ univ.filter (fun x => cell s x = c), err s x := by
    by_cases live : ∃ x, cell s x = c ∧ ok s x = true
    · exact le_add_of_le_of_nonneg (dense s c live)
        (sum_nonneg fun x _ => by unfold err; split <;> simp)
    · refine (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_of_le
        (add_nonneg (sum_nonneg (fun _ _ => hη)) (cost _ _)) ?_)
      apply sum_le_sum
      intro x hx
      have bad : ¬ ok s x = true := fun h => live ⟨x,(mem_filter.mp hx).2,h⟩
      simpa only [err, if_neg bad] using hf x
  have bySeed (s : S) : |∑ x, f x| ≤
      (Fintype.card X : ℝ) * η + (∑ c, fee s c) + ∑ x, err s x := by
    rw [← sum_fiberwise univ (cell s) f]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum (s := univ) (fun c _ => each s c)
    rw [sum_add_distrib, sum_add_distrib, sum_fiberwise, sum_fiberwise] at h
    simpa using h
  have h := sum_le_sum (s := univ) (fun s _ => bySeed s)
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := err)] at h
  simpa only [sum_const, card_univ, nsmul_eq_mul, err] using h

#print axioms diameter
#print axioms wholeCells
end SampledReads
