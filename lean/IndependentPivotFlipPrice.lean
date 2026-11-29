import Std.Tactic

/-! The original optimized Boolean pivot price on independently flipped contacts. -/
namespace IndependentPivotFlipPrice

structure Contact where
  negative : Bool
  eligible : Bool
  offset : Bool

def advance (e : Contact) (critical : Bool) (a b : Nat) : Nat × Nat :=
  if critical then (if e.negative then (a,b+1) else (a+1,b)) else (a,b)

def price (signed : Bool) : List Contact → Nat → Nat → Nat
  | [], a, b => min a b
  | e::es, a, b =>
    let first := advance e (e.eligible && (signed && e.offset)) a b
    let second := advance e (e.eligible && !(signed && e.offset)) a b
    price signed es first.1 first.2 + price signed es second.1 second.2

/-- Summing the actual minimum over independently fair row coins is invariant
under all individual sign offsets, including ineligible rows and unequal banks. -/
theorem independentPrice (rows : List Contact) (a b : Nat) :
    price true rows a b = price false rows a b := by
  induction rows generalizing a b with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨negative,eligible,offset⟩
    cases negative <;> cases eligible <;> cases offset <;>
      simp [price,advance,ih,Nat.add_comm]

/-- Centering the bank difference accounts for the factor one half in the
repeat-contact estimate before the half probability of changing a row. -/
theorem minDifference (a b : Nat) :
    2*min a b + (a-b) + (b-a) = a+b := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

end IndependentPivotFlipPrice
