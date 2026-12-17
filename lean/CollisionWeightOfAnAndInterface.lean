import Mathlib

namespace CollisionWeightOfAnAndInterface
open Finset

/-- On splitting an affine input pair by this expression, equal-direction
    shift stays within a child. On each child the AND itself is affine. -/
def question (da db a b : Bool) : Bool :=
  if !da then a else if !db then b else a ^^ b

theorem direction (da db a b : Bool) :
    question da db (a ^^ da) (b ^^ db) = question da db a b := by
  decide +revert

theorem onChild (da db a b c : Bool) (hc : question da db a b = c) :
    (a && b) = (if !da then c && b else if !db then a && c else (!c) && a) := by
  decide +revert

variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]

def fiberSum (T : X → J) (a : X → ℝ) (j : J) :=
  ∑ x, if T x = j then a x else 0

theorem collect (T : X → J) (a : X → ℝ) (b : J → ℝ) :
    ∑ j, fiberSum T a j * b j = ∑ x, a x * b (T x) := by
  simp only [fiberSum, sum_mul]
  rw [sum_comm]
  simp

theorem pairs (T : X → J) (a : X → ℝ) :
    ∑ j, fiberSum T a j ^ 2 =
      ∑ x, ∑ y, if T x = T y then a x * a y else 0 := by
  simp only [sq]
  rw [collect T a (fiberSum T a)]
  refine sum_congr rfl fun x _ => ?_
  simp only [fiberSum, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : T x = T y
  · simp [h]
  · simp [h, Ne.symm h]

/-- The bound involves the *total mass of collisions*, which need not
    equal the reciprocal of the number of output names. -/
theorem weighted (T : X → J) (a : X → ℝ) (b : J → ℝ) (hb : ∀ j, b j ^ 2 ≤ 1)
    (err : ℝ) (diag : ∑ x, a x ^ 2 ≤ (Fintype.card X : ℝ))
    (tail :
       (∑ x, ∑ y, if T x = T y then a x * a y else 0) - ∑ x, a x ^ 2
          ≤ err * ∑ j, fiberSum T (fun _ => 1) j ^ 2) :
    (∑ x, a x * b (T x))^2 ≤
      (Fintype.card X + err * ∑ j, fiberSum T (fun _ => 1) j ^ 2) *
        (Fintype.card J : ℝ) := by
  rw [← collect T a b]
  refine (sum_mul_sq_le_sq_mul_sq univ (fiberSum T a) b).trans ?_
  apply mul_le_mul
  · rw [pairs]
    linarith
  · exact (sum_le_sum (s := univ) (fun j _ => hb j)).trans (by simp)
  · exact sum_nonneg (fun i _ => sq_nonneg _)
  · rw [← pairs T a] at tail
    have h : 0 ≤ ∑ j, fiberSum T a j ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
    linarith

theorem cannotIgnoreSkew :
    (60 : ℕ) * 64^2 < 18^2 * 1216 ∧ (18 : ℕ)^2 ≤ 16 * 60 := by decide

#print axioms direction
#print axioms onChild
#print axioms pairs
#print axioms weighted
#print axioms cannotIgnoreSkew

end CollisionWeightOfAnAndInterface
