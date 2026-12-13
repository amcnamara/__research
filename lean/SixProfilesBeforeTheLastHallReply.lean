import Std

/- Ordered coordinates are zero based. The last free coordinate is bit
   three. Its prescribed values at the three doubles are a, b and c. -/
namespace SixProfilesBeforeTheLastHallReply

def hit (rows : List Nat) (i j : Nat) (u v : Bool) : Bool :=
  rows.any fun w => (w.testBit i == u) && (w.testBit j == v)

def checks (rows : List Nat) : Bool :=
  (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      i == j || [false, true].all fun a =>
        [false, true].all fun b => hit rows i j a b

def appendBit (x : Nat) (b : Bool) : Nat := x + if b then 8 else 0

def threeOld (a b c : Bool) : List Nat :=
  [appendBit 6 a, appendBit 5 b, appendBit 3 c,
   appendBit 1 (!b), appendBit 2 (!c), appendBit 4 (!a)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem cyclicChoice (a b c : Bool) : checks (threeOld a b c) = true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem fourOld : checks [3,5,6,9,10,12] = true := by decide +kernel

#print axioms cyclicChoice
#print axioms fourOld
end SixProfilesBeforeTheLastHallReply
