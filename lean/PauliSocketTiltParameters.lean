import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.ExponentialBounds

/-! The registered signed-socket constants and a rational enclosure for the logarithmic rate. -/
namespace PauliSocket

def base : Nat := 10^24
def zn : Nat := 994972537353826466283963
def un : Nat := 1001150902242120987965758
def unit : Nat := 2^60
def originNum : Nat := 1310503313758280116689834344057619972
noncomputable def z : ℝ := (zn:ℝ)/base
noncomputable def u : ℝ := (un:ℝ)/base
noncomputable def originCap : ℝ := (originNum:ℝ)/2^120
noncomputable def slope : ℝ := 23235/10^6
noncomputable def cut : ℝ := 3/32+1/10^12
noncomputable def targetRate : ℝ := 22/10^13
noncomputable def allowance (e : ℝ) : ℝ := originCap+4*slope/2^35+u^30*e
noncomputable def rate (a : ℝ) : ℝ := 30*cut*Real.log z - Real.log a -
    60*Real.log 2/3571320

theorem z_pos : 0<z := by norm_num [z,zn,base]
theorem u_pos : 0<u := by norm_num [u,un,base]

private theorem log_interval (x : ℝ) (hx : 0<x) (h1 : x≤1) (n : Nat) :
    |(∑ j ∈ Finset.range n, (1-x)^(j+1)/(j+1)) + Real.log x| ≤
      (1-x)^(n+1)/x := by
  have ha : |1-x| = 1-x := abs_of_nonneg (sub_nonneg.mpr h1)
  have h := Real.abs_log_sub_add_sum_range_le (x:=1-x) (by rw [ha]; linarith) n
  simpa only [ha,sub_sub_cancel] using h

private theorem log_z_enclosure :
    -(5040142853869854:ℝ)/10^18 ≤ Real.log z ∧
    Real.log z ≤ -(5040142853869850:ℝ)/10^18 := by
  have h := abs_le.mp (log_interval z z_pos (by norm_num [z,zn,base]) 8)
  norm_num [Finset.sum_range_succ,z,zn,base] at h ⊢
  constructor <;> linarith only [h.1,h.2]

private theorem log_at_44_upper :
    Real.log ((985913114919081220:ℝ)/10^18) ≤ -(14187047005511523:ℝ)/10^18 := by
  have h := (abs_le.mp (log_interval (985913114919081220/10^18) (by norm_num) (by norm_num) 10)).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_at_53_upper :
    Real.log ((985913114919022495:ℝ)/10^18) ≤ -(14187047005571087:ℝ)/10^18 := by
  have h := (abs_le.mp (log_interval (985913114919022495/10^18) (by norm_num) (by norm_num) 10)).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem base_rate : (226:ℝ)/10^14 < rate (allowance (1/2^53)) := by
  have a : 0 < allowance (1/2^53) := by norm_num [allowance,originCap,originNum,slope,u,un,base]
  have b : allowance (1/2^53) ≤ (985913114919022495:ℝ)/10^18 := by
    norm_num [allowance,originCap,originNum,slope,u,un,base]
  have h := (Real.log_le_log a b).trans log_at_53_upper
  have ht := (abs_le.mp Real.log_two_near_10).2
  unfold rate cut
  linarith only [h,ht,log_z_enclosure.1]

theorem expanded_rate : targetRate < rate (allowance (1/2^44)) := by
  have a : 0 < allowance (1/2^44) := by norm_num [allowance,originCap,originNum,slope,u,un,base]
  have b : allowance (1/2^44) ≤ (985913114919081220:ℝ)/10^18 := by
    norm_num [allowance,originCap,originNum,slope,u,un,base]
  have h := (Real.log_le_log a b).trans log_at_44_upper
  have ht := (abs_le.mp Real.log_two_near_10).2
  unfold rate cut targetRate
  linarith only [h,ht,log_z_enclosure.1]

theorem repaired_margin : (3:ℝ)/32 + 99/10^14 < cut-(1/2^48)/15 := by norm_num [cut]

#print axioms PauliSocket.base_rate
#print axioms PauliSocket.expanded_rate
end PauliSocket
