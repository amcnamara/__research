import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith

namespace QuantumCountWindow

variable {E : Type*} [NormedAddCommGroup E]

structure Step (E : Type*) [NormedAddCommGroup E] where
  f : E → E
  short : ∀ a b, dist (f a) (f b) ≤ dist a b

def run (l : List (Step E)) (x : E) := l.foldl (fun u p => p.f u) x
def cost (l : List (Step E)) (x : E) := (l.map (fun p => dist (p.f x) x)).sum

/-- The costs are computed on x before any of the tests. -/
theorem accumulated (l : List (Step E)) (x y : E) :
    dist (run l y) x ≤ dist y x + cost l x := by
  induction l generalizing y with
  | nil => simp [run, cost]
  | cons p l ih =>
    change dist (run l (p.f y)) x ≤ _
    apply (ih (p.f y)).trans
    have h := (dist_triangle (p.f y) (p.f x) x).trans
      (add_le_add_right (p.short y x) (dist (p.f x) x))
    simp only [cost, List.map_cons, List.sum_cons]
    linarith

theorem finalYes (l : List (Step E)) (x : E) (yes : Step E) (r : ℝ)
    (base : 2*r ≤ ‖yes.f x‖) (early : cost l x ≤ r) :
    r ≤ ‖yes.f (run l x)‖ := by
  have h := (yes.short (run l x) x).trans (accumulated l x x)
  rw [dist_self, zero_add] at h
  have t := dist_triangle (yes.f x) (yes.f (run l x)) 0
  rw [dist_zero_right, dist_zero_right, dist_comm (yes.f x)] at t
  linarith

open Finset
theorem separated (z c r : ℝ) (n : ℕ) (hz : 0 ≤ z) (hz' : z < 1)
    (hc : 0 ≤ c) (h : c*z ≤ r*(1-z)) :
    ∑ j ∈ range n, c*z*z^j ≤ r := by
  rw [← mul_sum]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hz')
  rw [mul_assoc, geom_sum_mul_neg]
  have a := mul_nonneg (mul_nonneg hc hz) (pow_nonneg hz n)
  linarith

#print axioms accumulated
#print axioms finalYes
#print axioms separated
end QuantumCountWindow
