import Std

/-! The fifth left cell has singleton position one. Its other two contacts j,l agree.
    Each inequality is the tie's exclusion. Each three-term equality is a
    cell with three distinct nominations. All variables are natural bit values. -/
namespace BipartitePrismCopy

def rest (x y z a b c d e f g h i j k l : Nat) : Prop :=
  a=x ∧ a+b≤1 ∧ c=d ∧ c+y≤1 ∧ e=f ∧ e+z≤1 ∧ g=i ∧ g+h≤1 ∧
  g=j ∧ g+a≤1 ∧ b=c ∧ b+k≤1 ∧ d=e ∧ d+h≤1 ∧ f+i+l=1

def wrong (x y z a b c d e f g h i j k l : Nat) : Prop :=
  rest x y z a b c d e f g h i j k l ∧ j=k ∧ j+l≤1

-- The drafting query put that singleton at position two, which leaks x=1.
theorem wrongFifth :
    wrong 1 0 0 1 0 0 0 0 0 0 0 0 0 0 1 := by
  unfold wrong rest
  decide

theorem pin (x y z a b c d e f g h i j k l : Nat) :
    (rest x y z a b c d e f g h i j k l ∧ j=l ∧ j+k≤1) ↔
    (x=0 ∧ y=0 ∧ z=0 ∧ a=0 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧
     g=0 ∧ h=0 ∧ i=0 ∧ j=0 ∧ k=0 ∧ l=0) := by
  unfold rest
  constructor
  · rintro ⟨⟨rfl,h₁,rfl,h₂,rfl,h₃,rfl,h₄,rfl,h₅,rfl,h₆,rfl,h₇,h₈⟩,h₉,h₁₀⟩
    repeat' apply And.intro
    all_goals omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide

def ring (x y z a b c i j k : Nat) : Prop :=
  x+a+i=1 ∧ y+b+j=1 ∧ z+c+k=1 ∧ x+c≤1 ∧ y+a≤1 ∧ z+b≤1

theorem copy (x y z a b c i j k : Nat) (h : i=0 ∧ j=0 ∧ k=0) :
    ring x y z a b c i j k ↔
    ((x=0 ∧ y=0 ∧ z=0 ∧ a=1 ∧ b=1 ∧ c=1) ∨
     (x=1 ∧ y=1 ∧ z=1 ∧ a=0 ∧ b=0 ∧ c=0)) := by
  unfold ring
  omega

-- Three uses, one true incidence per row, eight active internal contacts
-- in each copy. The remaining activated contacts are its three terminals.
theorem cost (ones zeros n activated inactive : Nat)
    (size : n=ones+zeros) (uses : 3*ones=n)
    (wire : activated = 8*zeros+11*ones) (total : activated+inactive=24*n) :
    activated=9*n ∧ inactive=15*n ∧ activated+2*inactive=39*n := by omega

#print axioms wrongFifth
#print axioms pin
#print axioms copy
#print axioms cost
end BipartitePrismCopy
