import Std

namespace TwoAffineValues

abbrev F := Fin 3

/-- Matching both negative tails up to a constant. -/
theorem rejoin : ∀ a b c x : F,
    let s := a+b+c
    let A := a+s
    let B := b+s
    A+B=0-c ∧ (0-B)=A+c ∧ (0-A)=B+c ∧ x+s=x+a+b+c := by
  decide +kernel

/-- After substituting conservation, the two choices see adjacent jumps. -/
theorem incoming : ∀ t x y a b : F,
    (t-x-y+a=y+b) ↔ x-y=t+a+b+b := by
  decide +kernel

theorem outgoing : ∀ t x y : F,
    (t-x-y=x) ↔ x-y=0-t := by
  decide +kernel

theorem forcedLeft : ∀ a b d e : F,
    b ≠ a → (d=a ∨ e=0) → d=b → e=0 := by
  decide +kernel

theorem normalizeJump : ∀ d t t' b : F,
    (d=t'+b ↔ d+t=t+t'+b) ∧ (d=0-t ↔ d+t=0) := by
  decide +kernel

abbrev bit (a : F) := a=0 ∨ a=1

/-- The only local patterns where both difference constructions vanish. -/
theorem loss : ∀ n a b c d : F,
    bit a → bit b → bit c → bit d →
    n-1+(n+1)*a-b=0 → (n+n-1)*(1+d)+c=0 →
    (n=0 ∧ a=1 ∧ b=0 ∧ c=1 ∧ d=0) ∨
    (n=1 ∧ b=0 ∧ c=1) ∨ (n=2 ∧ b=1 ∧ c=0) := by
  decide +kernel

/-- At the excluded trit, the only two possible sums never vanish together. -/
theorem failure : ∀ n r : F,
    (n+n-r ≠ 0 ∧ r+2-n-n ≠ 0) ↔ r=n+n-1 := by
  decide +kernel

#print axioms rejoin
#print axioms incoming
#print axioms outgoing
#print axioms forcedLeft
#print axioms normalizeJump
#print axioms loss
#print axioms failure

end TwoAffineValues
