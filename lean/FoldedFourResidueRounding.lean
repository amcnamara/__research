import Std.Tactic

namespace FoldedFourResidueRounding

/-- Signed exterior values; each even residue admits either Boolean truth. -/
inductive Port where
  | zeroFalse | zeroTrue | twoFalse | twoTrue | oneTrue | threeFalse

def color : Port → Nat
  | .zeroFalse | .zeroTrue => 0
  | .twoFalse | .twoTrue => 2
  | .oneTrue => 1
  | .threeFalse => 3

def truth : Port → Bool
  | .zeroTrue | .twoTrue | .oneTrue => true
  | _ => false

def evenPort (x : Port) : Int := if color x % 2 = 0 then 1 else 0

def realCharacter (k : Nat) : Int :=
  if k%4 = 0 then 1 else if k%4 = 2 then -1 else 0

/-- The occupied even endpoints pay for every extra equal Boolean pair under
an arbitrary compatible rounding of the two actual signed slot values. -/
theorem roundedPair (a b : Port) :
    (if truth a = truth b then (2:Int) else 0) + realCharacter (color a+color b)
      ≤ 1+evenPort a+evenPort b := by
  cases a <;> cases b <;> decide

/-- Orthogonality at the target residue 2, with integer normalization. -/
theorem targetCharacter (k : Fin 4) :
    (if k.val = 2 then (4:Int) else 0) =
      1-2*realCharacter k.val+(if k.val % 2 = 0 then (1:Int) else -1) := by
  rcases k with ⟨n,h⟩
  change (if n = 2 then (4:Int) else 0) =
    1-2*realCharacter n+(if n % 2 = 0 then (1:Int) else -1)
  have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hs with h | h | h | h <;> subst n <;> decide

end FoldedFourResidueRounding
