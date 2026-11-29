import Std.Tactic

/-! Discrete identities used in the all-zero matching guard degree comparison. -/
namespace InactiveGuardDegreeScale

def bit (x : Bool) : Int := if x then 1 else 0
def spin (x : Bool) : Int := 1-2*bit x
def falseBit (neg x : Bool) : Int := if x == neg then 1 else 0
def cost (a b c z : Int) : Int := a*b - 2*a*z - 2*b*z + 3*z + z*c

/-- Minimizing the new bit gives exactly the original signed-clause loss. -/
theorem private_minimum : ∀ a b c z : Bool,
    bit a*bit b*bit c ≤ cost (bit a) (bit b) (bit c) (bit z) ∧
    cost (bit a) (bit b) (bit c) (bit (a && b)) = bit a*bit b*bit c := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The sign of each of the eight fields is checked on the original raw assignment.
The sign flags are true for a negative literal. -/
theorem printed_signs : ∀ na nb nc a b c z : Bool,
    4 * cost (falseBit na a) (falseBit nb b) (falseBit nc c) (bit z) =
      4-spin na*spin a-spin nb*spin b+spin nc*spin c-3*spin z
      +spin na*spin nb*spin a*spin b+2*spin na*spin a*spin z
      +2*spin nb*spin b*spin z-spin nc*spin c*spin z := by decide

/-- Dividing by the positive denominator gives a mean dependency count at most 2/3. -/
theorem past_budget (L cap den : Nat) (degree : L ≤ cap) (mark : den = 4*cap+1) :
    3*(2*L) ≤ 2*(den-L) := by omega

/-- d=2^(-beta), D=2*k. A complete nonconstant lane family costs <= 2^(-10D). -/
theorem lane_exponent (k : Nat) (degree : 4 ≤ k) :
    3*(2*k)+4+10*(2*k) ≤ 128*(k-1) := by omega

/-- Number of logical and filler names in the explicitly printed search reduction. -/
theorem names_bound (n m : Nat) (used : n ≤ 3*m) :
    (n+m)+12*m+2*(n+m) ≤ 24*m := by omega

/-- Charge one nat per new binary entropy bit, including a second copy of the full
palette to cover all nonconstant occurrence lanes. -/
theorem cold_margin (m : Nat) : 300*m+16*m+2*(24*m) ≤ 384*m := by omega

#print axioms private_minimum
#print axioms printed_signs
#print axioms past_budget
#print axioms lane_exponent
#print axioms names_bound
#print axioms cold_margin

end InactiveGuardDegreeScale
