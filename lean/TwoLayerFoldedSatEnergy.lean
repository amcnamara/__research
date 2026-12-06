import Std.Tactic

namespace TwoLayerFoldedSat

/-- Crossed endpoint differences separate into a difference of layer sums
and a sum of layer differences. The factor two keeps the identity integral. -/
theorem crossed_square (a b c d : Int) :
    2 * ((a-d)^2 + (b-c)^2) =
      ((a+b)-(c+d))^2 + ((a-b)+(c-d))^2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm]
  omega

/-- A fresh optional coordinate puts at least its smaller weight on both
parities, for arbitrary parity masses of all the other coordinates. -/
theorem parity_step_floor (low gap even odd : Nat) :
    low*(even+odd) ≤ low*even+(low+gap)*odd ∧
    low*(even+odd) ≤ (low+gap)*even+low*odd := by
  simp only [Nat.mul_add, Nat.add_mul]
  omega

#print axioms crossed_square
#print axioms parity_step_floor
end TwoLayerFoldedSat
