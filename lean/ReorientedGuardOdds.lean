import Std

namespace ReorientedGuardOdds

theorem changeControl (flip gate z : Bool) :
    ((z ^^ flip) && gate) = ((z && gate) ^^ (flip && gate)) ∧
    (((z && gate) ^^ (flip && gate)) ^^ (flip && gate)) = (z && gate) := by
  cases flip <;> cases gate <;> cases z <;> decide

structure Row where
  gate : Bool
  flag : Bool
  den : Nat
  one : Nat
  positive : 0 < den
  light : 2*one ≤ den

/-- At a disabled gate a zero flag costs no probability. -/
def mass (r : Row) : Nat :=
  if r.gate then (if r.flag then r.one else r.den - r.one)
  else (if r.flag then 0 else r.den)

def bit (r : Row) : Nat := if r.flag then 1 else 0

theorem charge (r : Row) : 2^(bit r)*mass r ≤ r.den := by
  obtain ⟨g,x,n,a,_,cost⟩ := r
  cases g <;> cases x <;> simp [bit,mass] <;> omega

def prodN : List Nat → Nat
  | [] => 1
  | a :: l => a * prodN l

theorem prefixCharge (rows : List Row) :
    2^((rows.map bit).sum)*prodN (rows.map mass) ≤ prodN (rows.map Row.den) := by
  induction rows with
  | nil => decide
  | cons r rest ih =>
    simp only [List.map_cons,List.sum_cons,prodN,Nat.pow_add]
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (charge r) ih

#print axioms changeControl
#print axioms charge
#print axioms prefixCharge

end ReorientedGuardOdds
