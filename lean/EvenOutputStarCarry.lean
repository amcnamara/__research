import Std.Tactic

namespace EvenOutputStarCarry

structure Slot where
  negative : Bool
  left : Bool
  right : Bool

def signedBit (negative value : Bool) : Int :=
  if value then (if negative then -1 else 1) else 0

def signedSum (row : List Slot) (value : Slot → Bool) : Int :=
  (row.map (fun s => signedBit s.negative (value s))).sum

/-- The exact integral carry identity before dividing a signed star by two. -/
theorem rowCarry (row : List Slot) :
    signedSum row (fun s => xor s.left s.right) =
    signedSum row Slot.left + signedSum row Slot.right -
      2*signedSum row (fun s => s.left && s.right) := by
  induction row with
  | nil => decide
  | cons s tail ih =>
    obtain ⟨sign,a,b⟩ := s
    simp only [signedSum,List.map_cons,List.sum_cons] at ih ⊢
    cases sign <;> cases a <;> cases b <;> simp [signedBit] at * <;> omega

/-- Signed kernel lifts add modulo the image of the binary scope matrix. -/
theorem dividedCarry (row : List Slot)
    (hl : signedSum row Slot.left % 2 = 0)
    (hr : signedSum row Slot.right % 2 = 0) :
    (signedSum row (fun s => xor s.left s.right) / 2) % 2 =
    (signedSum row Slot.left / 2 + signedSum row Slot.right / 2 +
       signedSum row (fun s => s.left && s.right)) % 2 := by
  rw [rowCarry]
  omega

/-- The same two folded names have opposite relative signs on two real faces. -/
theorem oppositeFacePair (a b : Int)
    (first : (a+b)%4 = 0) (second : (a-b)%4 = 0) :
    a%2 = 0 ∧ b%2 = 0 := by omega

end EvenOutputStarCarry
