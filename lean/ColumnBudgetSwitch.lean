import Std

/-! Two local identities in the exact reconstruction of repeated signed losses. -/
namespace ColumnBudgetSwitch

-- Index 1..7 by the low three binary digits. An even set of nonzero
-- directions with zero vector sum is a linear function of the direction.
theorem directionKernel :
    ∀ a b c d e f g : Bool,
    (a ^^ b ^^ c ^^ d ^^ e ^^ f ^^ g) = false →
    (a ^^ c ^^ e ^^ g) = false →
    (b ^^ c ^^ f ^^ g) = false →
    (d ^^ e ^^ f ^^ g) = false →
    c = (a ^^ b) ∧ e = (a ^^ d) ∧ f = (b ^^ d) ∧ g = (a ^^ b ^^ d) := by
  decide

-- At arbitrary multiplicities the difference of the activated shared
-- labels is exactly twice the change of forbidden-corner loss.
def occ (x : Bool) : Int := if x then 1 else 0
def lab (a b c : Bool) : Int :=
  occ (a && c) + occ (b && c)
theorem signedChange (a b c : Bool) (r s : Int) :
    (r * lab a b c + s * lab (!a) (!b) c) -
    (s * lab a b c + r * lab (!a) (!b) c) =
    2 * ((r * occ (a && b && c) + s * occ ((!a) && (!b) && c)) -
      (s * occ (a && b && c) + r * occ ((!a) && (!b) && c))) := by
  cases a <;> cases b <;> cases c <;> simp [lab, occ] <;> omega

-- The three private directions 3, 5 and 6 give a local count at the
-- common endpoint, before subtracting any shared labels.
theorem localMultiplicity (a b c : Int) :
    (a+b) + (a+c) - (b+c) = 2*a := by
  omega

#print axioms directionKernel
#print axioms signedChange
#print axioms localMultiplicity

end ColumnBudgetSwitch
