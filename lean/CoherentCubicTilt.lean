import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Eliminate the two square-root remainders of a fixed entropy test.
The hypotheses come from the unnormalized Gibbs root error and half-step
Golden–Thompson commutator bound in the linked proof. -/

namespace CoherentCubicTilt

theorem absorb {x y skew a b slack r score budget h : ℝ} (hr : 0 ≤ r)
    (travel : skew ≤ a*x+b*y)
    (energy : x^2+y^2 ≤ slack)
    (change : score-budget+slack ≤ 2*r*skew+2*h*r^2) :
    score-budget ≤ (2*h+a^2+b^2)*r^2 := by
  have hm := mul_le_mul_of_nonneg_left travel hr
  linear_combination 2*hm+energy+change+sq_nonneg (x-a*r)+sq_nonneg (y-b*r)

theorem deficit {score leakage cost m a b h r η P δ : ℝ} (hh : 0 ≤ h)
    (test : P ≤ score)
    (gap : leakage ≤ (1-δ)*P)
    (error : η ≤ δ*P/2)
    (absorbed : score-(leakage+η) ≤ (2*h+a^2+b^2)*r^2)
    (strip : r^2 ≤ m*cost) :
    δ*P/2 ≤ (2*h+a^2+b^2)*m*cost := by
  have lift := mul_le_mul_of_nonneg_left strip (show 0 ≤ 2*h+a^2+b^2 by positivity)
  linear_combination test+gap+error+absorbed+lift

end CoherentCubicTilt
#print axioms CoherentCubicTilt.absorb
#print axioms CoherentCubicTilt.deficit
