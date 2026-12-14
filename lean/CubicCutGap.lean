import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace CubicCutGap

open Finset

/-- The gap between two heavy ends can use at most one more bit than
the actual number of interior cuts missing both lists. -/
theorem chargeGap (m : Nat) (pos : 0 < m) (A B : Nat → Prop)
    [DecidablePred A] [DecidablePred B] (left : A 0) (right : B m) :
    ∃ i j, i < j ∧ j ≤ m ∧ A i ∧ B j ∧
      j-i ≤ ((Ioo 0 m).filter (fun k => ¬A k ∧ ¬B k)).card + 1 := by
  let ends := (Ioc 0 m).filter B
  have ne : ends.Nonempty := ⟨m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,le_rfl⟩,right⟩⟩
  let j := ends.min' ne
  have memj : j ∈ ends := min'_mem _ _
  obtain ⟨hj,bj⟩ := mem_filter.mp memj
  obtain ⟨jp,jm⟩ := mem_Ioc.mp hj
  let starts := (range j).filter A
  have na : starts.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr jp,left⟩⟩
  let i := starts.max' na
  have memi : i ∈ starts := max'_mem _ _
  obtain ⟨hi,ai⟩ := mem_filter.mp memi
  have ij := mem_range.mp hi
  refine ⟨i,j,ij,jm,ai,bj,?_⟩
  have sub : Ioo i j ⊆ (Ioo 0 m).filter (fun k => ¬A k ∧ ¬B k) := by
    intro k hk
    obtain ⟨ik,kj⟩ := mem_Ioo.mp hk
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,?_,?_⟩
    · intro ak
      have ki : k ≤ i := starts.le_max' k (mem_filter.mpr ⟨mem_range.mpr kj,ak⟩)
      exact Nat.not_le_of_gt ik ki
    · intro bk
      have jk : j ≤ k := ends.min'_le k (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,bk⟩)
      exact Nat.not_le_of_gt kj jk
  have c := card_le_card sub
  rw [Nat.card_Ioo] at c
  omega

/-- The square-root cross terms are paid once, with the sum of the
true discarded squared masses. -/
theorem chargeTails {I : Type} (s : Finset I) (x y miss : I → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (base : ∑ i ∈ s, x i ^ 2 ≤ a ^ 2)
    (tail : ∑ i ∈ s, y i ^ 2 ≤ b ^ 2)
    (pay : ∀ i ∈ s, miss i ≤ (x i+y i)^2) : ∑ i ∈ s, miss i ≤ (a+b)^2 := by
  have c := (sum_mul_sq_le_sq_mul_sq s x y).trans
    (mul_le_mul base tail (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have est : ∑ i ∈ s, x i * y i ≤ a*b := by
    rw [← mul_pow] at c
    exact le_of_sq_le_sq c (mul_nonneg ha hb)
  calc
    _ ≤ ∑ i ∈ s, (x i+y i)^2 := sum_le_sum pay
    _ = (∑ i ∈ s, x i ^ 2) + 2*(∑ i ∈ s, x i*y i) + ∑ i ∈ s, y i ^ 2 := by
      simp only [add_sq,mul_sum,sum_add_distrib,mul_assoc]
    _ ≤ _ := by nlinarith

#print axioms chargeGap
#print axioms chargeTails

end CubicCutGap
