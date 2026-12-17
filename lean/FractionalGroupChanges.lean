import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FractionalGroupChanges
open Finset

theorem minority (x y : ℝ) (hx : 2*x ≤ 1) (hy : 2*y ≤ 1)
    (ny : 0 ≤ y) : x ≤ x+y-2*x*y ∧ 2*(x+y-2*x*y) ≤ 1 := by
  constructor
  · nlinarith only [mul_nonneg ny (sub_nonneg.mpr hx)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]

/-- Any sign chosen for the group has mean distance at least the
minority. Use a second moment to pay for the empirical fluctuation. -/
theorem absolute (p x y a : ℝ) (hx : x ≤ p) (hy : x ≤ 1-p)
    (ha : |y-p| ≤ a) : x-a ≤ min y (1-y) := by
  obtain ⟨m,n⟩ := abs_le.mp ha
  exact le_min (by linarith) (by linarith)

/-- The profile of a symmetrized opponent is controlled by the
larger original minority mass, even when the two masks coincide. -/
theorem deviation (s t c x : ℝ) (h : s - t ≤ x) (hx : x*x ≤ c*s)
    (hc : 0 ≤ c) (hs : 4*c ≤ s) : s ≤ 2*t := by
  by_contra! e
  have a : 0 ≤ s := by linarith
  have b : s < 2*x := by linarith
  nlinarith only [hx,mul_le_mul_of_nonneg_right hs a,
    mul_pos (sub_pos.mpr b) (show 0 < 2*x+s by linarith)]

/-- Linear interpolation, with a relative quadratic remainder, applies
to a random overlap when the total displacement is bounded. -/
theorem smooth (I : Type*) [Fintype I] (p f x : I → ℝ)
    (b c v g : ℝ) (hp : ∀ i, 0 ≤ p i)
    (mp : ∑ i, p i = 1) (mx : ∑ i, p i * x i = 0)
    (mv : ∑ i, p i * (x i)^2 ≤ v)
    (hc : 0 ≤ c) (h : ∀ i, f i ≤ b + g*x i + c*((x i)^2+1)) :
    ∑ i, p i * f i ≤ b + c*(v+1) := by
  have aux (i : I) : p i * f i ≤ p i * b + g*(p i * x i) +
      c*(p i * (x i)^2 + p i) := by
    nlinarith only [mul_le_mul_of_nonneg_left (h i) (hp i)]
  have a := sum_le_sum (s := univ) fun i _ => aux i
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,
    sum_add_distrib,mx,mp] at a
  linarith only [a,mul_le_mul_of_nonneg_left mv hc]

/-- A uniform conditional answer may forget a vertex, but the joint
observable still contains the product of the two parity signs. -/
theorem shared (x y : ℝ) (a : x*x = 1) (b : y*y = 1) :
    (x*y)*(x*y) = 1 := by
  calc
    _ = (x*x)*(y*y) := by ring
    _ = 1 := by rw [a,b,one_mul]

#print axioms minority
#print axioms absolute
#print axioms deviation
#print axioms smooth
#print axioms shared
end FractionalGroupChanges
