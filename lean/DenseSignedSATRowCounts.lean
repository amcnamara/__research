import Std.Tactic

/-! Positive row tests and the loss of one counted clause per puncture. -/
namespace DenseSignedSATRowCounts

def signs : List (Bool × Bool × Bool) :=
  [ (false,false,false), (false,false,true), (false,true,false), (false,true,true),
    (true,false,false), (true,false,true), (true,true,false), (true,true,true) ]

def accepted (x y z : Bool) (s : Bool × Bool × Bool) : Bool :=
  (x != s.1) || (y != s.2.1) || (z != s.2.2)

theorem signed_site_count (x y z : Bool) :
    (signs.filter (fun s => accepted x y z s && s.1)).length =
      (if x then 3 else 4) := by
  cases x <;> cases y <;> cases z <;> decide

def upperHit (allRequired outside negative : Bool) : Bool :=
  allRequired && (outside || negative)

def lowerHit (allRequired outside negative : Bool) : Bool :=
  outside || (allRequired && negative)

theorem equality_reads_sign (b : Bool) :
    upperHit true false b = b ∧ lowerHit true false b = b := by cases b <;> decide

theorem after_punctures (base k lost : Nat) (bit : Bool) (h : lost < k) :
    base + 3*k < base + (if bit then 3 else 4)*k - lost ↔ bit = false := by
  cases bit <;> simp <;> omega

-- The diagonal token moves to two different slots when the two missing signs
-- flip in opposite orders. All other sign positions of the scope are fixed.
def moveToken (old new token : Bool × Bool) := if token = new then old else token

theorem square_paths (a b : Bool) :
    let start := (a,b)
    let first := (!a,b)
    let second := (a,!b)
    let stop := (!a,!b)
    moveToken first stop (moveToken start first stop) ≠
      moveToken second stop (moveToken start second stop) := by
  cases a <;> cases b <;> decide

#print axioms signed_site_count
#print axioms after_punctures
#print axioms square_paths
end DenseSignedSATRowCounts
