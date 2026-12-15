import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoSteeredLabels

theorem perMask (N t : ℝ) (hn : 2 ≤ N) (ht : 0 ≤ t)
    (root : t^2 = 2) :
    N^3/5 ≤ (N-1)^2*(t*N-1) := by
  have h : 7/5 ≤ t := by nlinarith
  have first : N^2/4 ≤ (N-1)^2 := by nlinarith
  have second : 4*N/5 ≤ t*N-1 := by nlinarith
  have product := mul_le_mul first second (show 0 ≤ 4*N/5 by linarith)
    (sq_nonneg _)
  linarith

theorem joint (n p c R g : ℝ) (hn : 1 ≤ n) (hp : p*n ≤ 1)
    (hc : c*n ≤ 4*R^2) (pc : 0 ≤ p) (hg : g^2 ≤ 16*c*p) :
    (g*n)^2 ≤ (8*R)^2 := by
  have np : 0 ≤ n := by linarith
  have hh := mul_le_mul hc hp (mul_nonneg pc np)
    (show 0 ≤ 4*R^2 by nlinarith [sq_nonneg R])
  have gg := mul_le_mul_of_nonneg_right hg (sq_nonneg n)
  linarith

#print axioms perMask
#print axioms joint
end TwoSteeredLabels
