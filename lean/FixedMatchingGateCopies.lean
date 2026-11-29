import Std.Tactic

/-! Integer estimates for pinned occurrence rings and their weighted support enumeration. -/
namespace FixedMatchingGateCopies

/-- Every used degree is 2k or 2k+1 and the actual wire strength is max(1,k). -/
theorem cold_lane (k tail : Nat) (parity : tail ≤ 1) :
    16*(2*k+tail)+2 ≤ 128*(max 1 k) := by omega

/-- Cancellation of an active false-literal envelope spends one inverse temperature.
This implication gives the sampler's exponent once the stronger counting test holds. -/
theorem measured_slack (D capacity : Nat) (allocated : 16*D+2 ≤ capacity) :
    12*D + (4*D+2) ≤ capacity := by omega

theorem degree_power (D : Nat) : D+1 ≤ 2^D := by
  induction D with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Two neighbors for every incident clause. The exact measured lane excess is a/b. -/
theorem previous_reads (D a b : Nat) (positive : 0 < D)
    (envelope : a*2^(12*D) ≤ b) : 4*D*a ≤ b := by
  have h : 4*D ≤ 2^(12*D) := by
    have := degree_power (12*D)
    omega
  calc
    4*D*a ≤ 2^(12*D)*a := Nat.mul_le_mul_right a h
    _ = a*2^(12*D) := Nat.mul_comm _ _
    _ ≤ b := envelope

/-- On support cost W, pay 2W bits for the rooted support, W for |z|=2,
and 3W for the full deleted neighborhood. Six bits per degree remain. -/
theorem disk_budget (W boundary : Nat) (neighbors : boundary ≤ 3*W) :
    2*W+W+boundary+6*W ≤ 12*W := by omega

#print axioms cold_lane
#print axioms measured_slack
#print axioms degree_power
#print axioms previous_reads
#print axioms disk_budget

end FixedMatchingGateCopies
