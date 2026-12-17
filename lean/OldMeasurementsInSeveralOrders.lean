import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-!
A letter position may occur in many orders. Summing fixed contributions
one position type at a time leaves only the current interval visible to a
raw prefix. The binary data can be linearly recombined before summation.
-/

namespace OldMeasurementsInSeveralOrders
open Finset

variable {I C B G H : Type} [Fintype I] [Fintype C]
  [DecidableEq C] [LinearOrder B] [AddCommGroup G] [AddCommGroup H]

def part (c : I → C) (j : C) (v : I → G) :=
  ∑ i, if c i = j then v i else 0

theorem merge (c : I → C) (b : C → B) (t : B) (v : I → G) (f : G →+ H) :
    (∑ i, if b (c i) < t then f (v i) else 0) =
    ∑ j, if b j < t then f (part c j v) else 0 := by
  classical
  calc
    _ = ∑ i, ∑ j, if b j < t then (if c i = j then f (v i) else 0) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (c i)]
      · simp
      · intro j _ h
        simp [Ne.symm h]
      · simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases h : b j < t
      · simp only [h,if_true,part,map_sum]
        apply sum_congr rfl
        intro i _
        split <;> simp
      · simp [h]

theorem insideInterval (c : I → C) (b : C → B) (t : B)
    (v v' : I → G) (f : G →+ H) (seen : I → Prop) [DecidablePred seen]
    (fixed : ∀ j, part c j v = part c j v')
    (early : ∀ i, b (c i) < t → seen i)
    (late : ∀ i, seen i → b (c i) ≤ t)
    (here : ∀ i, b (c i) = t → v i = v' i) :
    (∑ i, if seen i then f (v i) else 0) =
    ∑ i, if seen i then f (v' i) else 0 := by
  have split (x : I → G) :
      (∑ i, if seen i then f (x i) else 0) =
        (∑ i, if b (c i) < t then f (x i) else 0) +
        ∑ i, if b (c i) = t ∧ seen i then f (x i) else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (b (c i)) t with h | h | h
    · simp [early i h, h, ne_of_lt h]
    · simp [h]
    · have hn : ¬seen i := fun a => (not_le.mpr h) (late i a)
      simp [hn, not_lt.mpr (le_of_lt h)]
  rw [split v, split v', merge c b t v f, merge c b t v' f]
  congr 1
  · simp_rw [fixed]
  · apply sum_congr rfl
    intro i _
    by_cases h : b (c i) = t
    · simp [here i h]
    · simp [h]

omit [Fintype C] in
theorem adjustable {L : Type} (slot : I → L) (c : I → C) (v w : I → G)
    (onto : Function.Surjective (fun bits : L → Bool =>
      fun j => part c j (fun i => if bits (slot i) then w i - v i else 0))) (g : C → G) :
    ∃ bits : L → Bool, ∀ j, part c j (fun i => if bits (slot i) then w i else v i) = g j := by
  obtain ⟨bits, h⟩ := onto (fun j => g j - part c j v)
  refine ⟨bits, fun j => ?_⟩
  have e := congrFun h j
  change part c j _ = g j - part c j v at e
  rw [eq_sub_iff_add_eq] at e
  rw [← e]
  unfold part
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : c i = j <;> cases t : bits (slot i) <;> simp [h,t]

#print axioms merge
#print axioms insideInterval
#print axioms adjustable
end OldMeasurementsInSeveralOrders
