import Std.Tactic

namespace MovableComponentCapacity

def bitCost (b : Bool) : Nat := if b then 1 else 0

/-- K−1 compulsory demands and two equality bits need precisely one extra
slot when the two terminal colors coincide. K is written as k+1. -/
theorem twoColorBits (k : Nat) (u v x y : Bool) :
    k + bitCost (u == x) + bitCost (v == y) - (k+1) =
      bitCost ((u == x) && (v == y)) := by
  cases u <;> cases v <;> cases x <;> cases y <;> simp [bitCost] <;> omega

theorem totalOverflow (loads : List Nat) :
    loads.sum ≤ (loads.map (fun n => n-1)).sum + loads.length := by
  induction loads with
  | nil => decide
  | cons a rest ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    omega

def fails (p a b : Bool) := !p && !a && !b

theorem originalAndComplement (p a b : Bool) :
    bitCost (fails p a b) + bitCost (fails p (!a) (!b)) =
      bitCost ((!p) && !(xor a b)) := by
  cases p <;> cases a <;> cases b <;> decide

/-- Both exterior signs are chosen to retain their XOR and put the first
literal true at the planted site bit. -/
theorem plantedFailure (p a b x plant : Bool) :
    let first := !(xor x plant)
    fails p first (xor first (xor a b)) =
      (((!p) && !(xor a b)) && xor x plant) := by
  cases p <;> cases a <;> cases b <;> cases x <;> cases plant <;> decide

end MovableComponentCapacity
