import Std

/-! Inward arithmetic for the two disjoint terminal constructions.
    The grid, the large power and both integer divisions reduce in kernel. -/
namespace OneMissingDiscount

def s : Nat := 10^24
abbrev Ends := Nat × Nat
def first : Ends := (65*s/1000, 73*s/100)

def parent (j k weightDen : Nat) (x y : Ends) : Ends :=
  let num := s^(1+j+k)
  let da := weightDen * (s+x.2)^j * (s+y.2)^k
  let db := weightDen * (s+x.1)^j * (s+y.1)^k
  ((num+da-1)/da, num/db)

def arm (d w : Nat) : Nat → Ends
  | 0 => first
  | n+1 => parent d 0 w (arm d w n) first

/-- Dlow/(Dlow*Dhigh) and Dhigh/(Dlow*Dhigh) differ enough after
    scaling by s. Use 1/4 plus 2^-20 of error and 1/5000 of slack per end. -/
def clearance (x y : Ends) : Bool :=
  let lo := s+x.1+y.1
  let hi := s+x.2+y.2
  decide (0 < lo ∧ lo < hi ∧
    5000 * 2^20 * s * (hi-lo) >
      (2500 * 2^20 + 10000 + 2 * 2^20) * lo * hi)

set_option maxRecDepth 1600
set_option maxHeartbeats 1200000

theorem mixed :
    clearance (parent 2 4 1 (arm 5 1 9) (arm 12 2 9)) (arm 12 2 10) = true := by
  decide +kernel

theorem both_unit :
    clearance (parent 2 4 1 (arm 5 1 15) (arm 14 2 15)) (arm 5 1 16) = true := by
  decide +kernel

#print axioms mixed
#print axioms both_unit
end OneMissingDiscount
