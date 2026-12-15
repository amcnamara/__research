import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoSurvivorParity

/-- Given an example let x and y be its signed agreements with the
two candidate bits, a,b their survival flags and t the null-sum mass.
The first two terms are the weakened single-tag coefficients. -/
theorem projection (x y a b t : ℝ) :
    (1-t/2)*a*x + (1-t/2)*b*y +
        (a*x*(t-b) + b*y*(t-a))/2 =
    a*(1-b)*x + b*(1-a)*y + a*b*((x+y)/2) := by ring

/-- The dual expression turns a lower bound on the signed numerator
into a positive coefficient without identifying either solution. -/
theorem heavy (p x y a b : ℝ) (h : p ≤ x+y+(a+b)/2) :
    p/3 ≤ max (max x y) (max a b) := by
  let m := max (max x y) (max a b)
  have hx : x ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy : y ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha : a ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : b ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  change p/3 ≤ m
  linarith

/-- Complete cancellation at both first tags loses at most half the
mass with exactly one survivor and at most the doubly forced mass. -/
theorem cancellation (u v s d : ℝ) (hu : u ≤ s) (hv : -v ≤ d)
    (h : u+2*v = 0) : u+v ≤ min (s/2) d := by
  apply le_min <;> linarith

theorem fixedWidth (t a : ℝ) (h : 2*(1-t)*a = t) :
    t*(1-t)*a - t^2/2 = 0 ∧
    2*t*(1-t)*a - t^2/2 = t^2/2 := by
  have e := congrArg (fun x : ℝ => t*x) h
  dsimp at e
  constructor <;> linarith

/-- The two-survivor sign average equals agreement on a forced mask
and zero on a flexible one. -/
theorem splitSign (x y : ℝ) (h : y = x ∨ y = -x) :
    ((x+y)/2 = x) ∨ ((x+y)/2 = 0) := by
  rcases h with e | e
  · left; linarith
  · right; linarith

#print axioms projection
#print axioms heavy
#print axioms cancellation
#print axioms fixedWidth
#print axioms splitSign
end TwoSurvivorParity
