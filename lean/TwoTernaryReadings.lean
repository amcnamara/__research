import Std

namespace TwoTernaryReadings

abbrev F := Fin 3

-- At a changed gap with original coefficient zero, forcing its
-- incoming term to zero eliminates the entire amplitude.
theorem changed : ∀ a b p w x y z : F, a ≠ 0 → b ≠ 0 → p ≠ 0 →
   a*x=0 → b*y+w*x=0 → p*z+y=0 → x=0 ∧ y=0 ∧ z=0 := by decide

theorem walk (t : Nat → F) (n : Nat)
    (start : t 0 = 0)
    (step : ∀ i, i < n → t i = 0 → t (i+1) = 0) :
    ∀ i, i ≤ n → t i = 0 := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro hi
    exact step i (by omega) (ih (by omega))

-- A functional killing the two four-digit motions at two starts
-- kills the original two-digit motion as well.
theorem columns : ∀ a b c d e : F,
   a+b-c+d=0 → a-b+c+d=0 → b+c-d+e=0 → b-c+d+e=0 → a+b=0 := by decide

-- The test at the last digit of the new block forces c=e.
theorem long_end : ∀ a b c d e : F, b=c+d+e → d=e → a=0-c-e →
    e=2*a+b+c+d-(c+c-c-e) → c=e := by decide

def charge : List F → List F → F
  | x::xs, y::ys => x*y + charge xs ys
  | _, _ => 0

def survive (ws : List (List F)) (x : List F) : Bool :=
  ws.all fun w => decide (x.length < w.length) || charge x w != 0

def census (ws : List (List F)) : Nat → List (List F)
  | 0 => [[]]
  | n+1 => (census ws n).flatMap fun xs =>
    [0::xs,1::xs,2::xs].filter (survive ws)

def two : List (List F) :=
  [[1,1],[1,0,1,2,0,2,2],[2,0,2,1,0,1,1],[1,2,2,0,2,1,0,1,1],
   [1,0,1,2,0,2,1,0,1,1],[1,0,1,2,2,0,2,1,0,1,1]]

def three : List (List F) :=
  [[1,1],[1,2,1,1],[1,1,2,1,2,2],[2,2,1,2,1,1]]

def short : List (List F) := [[1,1,2,1],[1,2,1,1],[1,1,0,2,1]]

def hasPair : List F → Bool
  | a::b::l => a+b == 0 || hasPair (b::l)
  | _ => false

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem small2 : census two 13 = [] := by decide
theorem small3 : census three 11 = [] := by decide
theorem four : census (short ++ [[1,0,1,2,1,2,0,2]]) 12 = [] := by decide

theorem alternate :
  (census (short ++ [[1,1,0,0,2,1],[1,1,0,0,0,2,1]]) 7).filter hasPair =
   [[1,2,1,2,1,2,1],[2,1,2,1,2,1,2]] := by decide

#print axioms changed
#print axioms walk
#print axioms columns
#print axioms long_end
#print axioms small2
#print axioms small3
#print axioms four
#print axioms alternate
end TwoTernaryReadings
