import Std

namespace PrismFixedBack

/-- External boundary either blocks the hub, or allows both states. -/
def dense (blocked : Bool) : Nat := if blocked then 11 else 15
def light (blocked : Bool) : Nat := if blocked then 24 else 26

theorem switch : ∀ b : Bool,
    26*dense b ≤ 15*light b ∧ 11*light b ≤ 24*dense b := by decide

/-- Six vertices of a Fibonacci continuation. -/
theorem six (x y : Nat) (lo : 3*x ≤ 2*y) (hi : y ≤ 2*x) :
    17*x ≤ 5*x+8*y ∧ 5*x+8*y ≤ 21*x := by omega

theorem endpoint_blocks :
    2 * (15:Nat)^6 < 17^6 ∧ 2 * (21:Nat)^6 < 24^6 := by decide

/-- The same positive number of copies is used on both tilted paths.
s is the number of vertices of a copy and n the original population. -/
theorem orders (n s r extra : Nat) (fit : s ≤ n) (bit : extra ≤ 1) :
    976562 + 6*r*(s+1+extra) +
    6*(12*(976562+6*r*(n+2)) + r*(n+1-s-extra)) =
    73*(976562+6*r*(n+2)) := by
  have eq : (s+1+extra) + (n+1-s-extra) = n+2 := by omega
  have mul := congrArg (fun t : Nat => r*t) eq
  dsimp only at mul
  rw [Nat.mul_add] at mul
  rw [Nat.mul_assoc 6 r, Nat.mul_assoc 6 r]
  omega

/-- Erasing the endpoints gives at most one invalid choice per four
pairs of independent configurations. a,b are vacant counts. -/
theorem bridge (a b c d : Nat) (u : c ≤ a) (v : d ≤ b) :
    (a+c)*(b+d) ≤ 4*(a*b+a*d+c*b) ∧
    3*((a+c)*(b+d)) ≤ 4*(a*b+a*d+c*b) := by
  have p : c*d ≤ a*b := Nat.mul_le_mul u v
  have q : c*d ≤ a*d := Nat.mul_le_mul_right d u
  have r : c*d ≤ c*b := Nat.mul_le_mul_left c v
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- Inequalities in the proof that the earlier pressure interval covers
both extreme answers near the crossing, with the true contact included. -/
theorem tile_means :
    3*(8*475-609*5:Nat) < 5*475 ∧
    3*(13*1883-3474*6:Nat) < 6*1883 ∧
    8*11 > (16:Nat)*5 ∧ 441*475 > (609:Nat)*311 ∧
    13*26 > (55:Nat)*6 ∧ 66*1883 > (3474:Nat)*35 := by decide

theorem pressure_width (t m : Nat) (many : 12*m ≤ t) (base : 976562 ≤ m) :
    6*t > 900*71680 ∧ 24*t - (10*t+15*m) > 900*100 := by omega

/-- Clear the factors due to one local switch and one bridge. -/
theorem estimate :
    24 * 4 * 2^16 < 11 * 3 * (2:Nat)^18 ∧ 19 * 7 < (17:Nat) * 10 := by decide

#print axioms switch
#print axioms six
#print axioms endpoint_blocks
#print axioms orders
#print axioms bridge
#print axioms tile_means
#print axioms pressure_width
#print axioms estimate

end PrismFixedBack
