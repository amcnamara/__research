import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OneParityFlag

theorem difference (s u v : ℝ) (hu : u^2=s^2+1)
    (hv : v^2=s^3+9*s^2/4+s+1) :
    (v-2*u-s/2+1)*(v+2*u+s/2-1)=(s-2)*(u-1)^2 := by
  linear_combination hv - (s+2)*hu

theorem strict (s u v : ℝ) (hs : 2 < s) (h : 0 ≤ u) (g : 0 ≤ v)
    (hu : u^2=s^2+1) (hv : v^2=s^3+9*s^2/4+s+1) :
    2*(2*u+s-2) < (2*u+s-2)+(v+s/2-1) := by
  have hu' : 1 < u := by nlinarith
  have hpos : 0 < (v-2*u-s/2+1)*(v+2*u+s/2-1) := by
    rw [difference s u v hu hv]
    exact mul_pos (sub_pos.mpr hs) (pow_pos (sub_pos.mpr hu') 2)
  have hplus : 0 ≤ v+2*u+s/2-1 := by linarith
  by_contra! hc
  have hm : v-2*u-s/2+1 ≤ 0 := by linarith
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hm hplus)) hpos

theorem dephased (s u w : ℝ) (hs : 2 ≤ s) (h : 0 ≤ u)
    (hu : u^2=s^2+1) (hw : w^2=2*s^2+1) :
    (2*u+s-2)+(s-1+w) < 2*(2*u+s-2) := by
  have hu' : 1 < u := by nlinarith
  have gap : (2*u-1)^2-w^2 = 2*(u-1)^2 := by linarith
  by_contra! hh
  have : 2*u-1 ≤ w := by linarith
  nlinarith [pow_pos (sub_pos.mpr hu') 2]

#print axioms difference
#print axioms strict
#print axioms dephased
end OneParityFlag
