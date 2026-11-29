import Std.Tactic

namespace NoisyGaugedParityQueries

structure BitMass where
  zero : Int
  one : Int

def character (a : BitMass) : Int := a.zero - a.one

def xorMass (a b : BitMass) : BitMass :=
  ⟨a.zero*b.zero + a.one*b.one, a.zero*b.one + a.one*b.zero⟩

theorem xorCharacter (a b : BitMass) :
    character (xorMass a b) = character a * character b := by
  simp [character, xorMass, Int.sub_mul, Int.mul_sub]
  omega

def combine : List BitMass → BitMass
  | [] => ⟨1, 0⟩
  | a :: rest => xorMass a (combine rest)

theorem convolutionCharacter (laws : List BitMass) :
    character (combine laws) = laws.foldr (fun a value => character a * value) 1 := by
  induction laws with
  | nil => decide
  | cons a rest ih => simp [combine, xorCharacter, ih]

def sign (b : Bool) : Int := if b then -1 else 1

def pivotTerm (a b s t c : Bool) : Int :=
  sign ((((a && b) != (a && s)) != (b && t)) != c)

/-- With an alternating pivot present, summing its two fair coordinates
gives half the original absolute mass and the corresponding quadratic correction. -/
theorem pairElimination (s t c : Bool) :
    pivotTerm false false s t c + pivotTerm false true s t c +
    pivotTerm true false s t c + pivotTerm true true s t c =
    2 * sign (c != (s && t)) := by
  cases s <;> cases t <;> cases c <;> decide

inductive PivotTree : Nat → Type
  | leaf (nonzero : Bool) : PivotTree 0
  | step {n : Nat} (retained discarded : PivotTree n) : PivotTree (n+1)

def pivotMass (hit miss : Nat) : {n : Nat} → PivotTree n → Nat
  | _, .leaf b => if b then 1 else 0
  | _, .step yes no => hit * pivotMass hit miss yes + 2*miss * pivotMass hit miss no

/-- Each pair is retained with weight hit and otherwise discarded with
weight miss. In units of 2(hit+miss), retaining the pair halves its signal. -/
theorem pivotBudget (hit miss n : Nat) (tree : PivotTree n) :
    pivotMass hit miss tree ≤ (hit+2*miss)^n := by
  induction tree with
  | leaf b => cases b <;> simp [pivotMass]
  | @step n yes no ihYes ihNo =>
    calc
      pivotMass hit miss (.step yes no) ≤ hit*(hit+2*miss)^n + 2*miss*(hit+2*miss)^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ihYes) (Nat.mul_le_mul_left _ ihNo)
      _ = (hit+2*miss)^(n+1) := by rw [← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

#print axioms convolutionCharacter
#print axioms pairElimination
#print axioms pivotBudget

end NoisyGaugedParityQueries
