import Std.Tactic

/-! Exact oriented wire determinant and geometry budgets for the marginalized guard. -/
namespace CommonGuardMarginal

/-- The four entries sum the three distinct ternary choices at an actual directed wire.
The activity is the inverse of the integer scale s. -/
theorem scaled_wire_determinant (s : Int) :
    (s*s+s+1)*(s*s+s+1) - (s*s+2*s)*(2*s+1) = (s*s-1)*(s*s-1) := by
  rw [show (2:Int)*s = s+s by omega]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,
    Int.mul_assoc]
  omega

/-- A spatial short-arc count of at most 8 rq costs at most a sixteenth of q². -/
theorem short_arc_budget (r q short : Nat) (size : 128*r ≤ q) (count : short ≤ 8*r*q) :
    16*short ≤ q*q := by
  have h := Nat.mul_le_mul_right q size
  simp only [Nat.mul_assoc] at h count
  omega

/-- A single batch still supplies a separated matching after screening off near cells. -/
theorem separated_pair_budget (t crossing short best radius pairs : Nat)
    (expansion : 3*t ≤ 20*crossing) (shortBudget : 16*short ≤ t)
    (fourBatches : crossing ≤ short + 4*best) (greedy : best ≤ 10*(radius*pairs)) :
    3*t ≤ 1600*(radius*pairs) := by omega

/-- The conditioning surcharge is paid once on the numerator and once on its normalization. -/
theorem normalized_log_surcharge (amount a norm : Int)
    (above : a ≤ amount) (belowNorm : -amount ≤ norm) : a-norm ≤ 2*amount := by omega

#print axioms scaled_wire_determinant
#print axioms short_arc_budget
#print axioms separated_pair_budget
#print axioms normalized_log_surcharge

end CommonGuardMarginal
