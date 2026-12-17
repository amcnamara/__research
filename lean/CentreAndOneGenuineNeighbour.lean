import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Prod

/- An additive period-two address chart. A label is the returned support.
   For each label the generator has its own untouched raw slot. Only this
   slot receives the update. The scoring function is otherwise arbitrary
   in the entire recompiled public data and the returned cut. -/
namespace CentreAndOneGenuineNeighbour
open Finset

variable {A Ω J : Type*} [AddCommGroup A]

def value (valid : A → Bool) (read : A → ℤ) (y z : A) : ℤ :=
  if valid y && valid z then read y - read z else 0

omit [AddCommGroup A] in
theorem turn (valid : A → Bool) (read : A → ℤ) (y z : A) :
    value valid read z y = -value valid read y z := by
  cases a : valid y <;> cases b : valid z <;> simp [value, a, b]

theorem swap (valid : A → Bool) (read : A → ℤ)
    (y δ : A) (two : δ + δ = 0) (b : Bool) :
    (if b then (-1 : ℤ) else 1) * value valid read y (y+δ) =
    value valid read (if b then y+δ else y) ((if b then y+δ else y) + δ) := by
  cases b
  · simp
  · simp only [if_true, neg_one_mul, add_assoc, two, add_zero]
    exact (turn _ _ _ _).symm

/-- A fixed tape under both readings. Give a mismatched support the zero
    function. For each challenge separately the sum over base masks
    recovers exactly the genuine adjacent-input sum. -/
theorem reported [Fintype J] [Fintype Ω]
    (two : ∀ δ : A, δ + δ = 0)
    (valid : A → Bool) (address : Ω → A)
    (report : Ω → J) (read : Ω → A → ℤ)
    (δ : A) (b : Bool) (shift : J → Ω ≃ Ω)
    (move : ∀ i x, address (shift i x) =
        if b then address x + δ else address x) [DecidableEq J] :
    (∑ i, ∑ x,
      if report (shift i x) = i then
        (if b then (-1 : ℤ) else 1) *
          value valid (read (shift i x)) (address x) (address x + δ)
      else 0) =
    ∑ x, value valid (read x) (address x) (address x + δ) := by
  calc
    _ = ∑ i, ∑ x,
          if report x = i then value valid (read x) (address x) (address x + δ)
          else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← (shift i).sum_comp (fun x => if report x = i then
           value valid (read x) (address x) (address x + δ) else 0)]
      refine sum_congr rfl fun x _ => ?_
      rw [swap valid _ _ δ (two δ) b, move]
    _ = _ := by
      rw [sum_comm]
      simp

/-- Total mass over legal neighbours is independent of the support
    reporting the eligible block and of the centre's parameter. -/
theorem contrast [Fintype A] (valid : A → Bool) (read : A → ℤ)
    (y : A) (good : valid y = true) :
    (∑ δ : A, value valid read y (y+δ)) =
      (∑ z : A, if valid z then (1 : ℤ) else 0) * read y -
      ∑ z : A, if valid z then read z else 0 := by
  change (∑ δ : A, value valid read y (Equiv.addLeft y δ)) = _
  rw [Equiv.sum_comp (Equiv.addLeft y) (value valid read y), sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  cases hz : valid z <;> simp [value, good, hz]

#print axioms reported
#print axioms contrast

end CentreAndOneGenuineNeighbour
