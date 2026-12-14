import Mathlib.Tactic

namespace PairPropagation

private theorem step : ∀ a b c d : Bool, xor a b = xor c d → a ≠ c → b ≠ d := by
  decide

/-- If two shared positions are linked by active equations that agree with
    the proposed potential, a forced departure propagates to the other site. -/
theorem propagates {α : Type*} (E : α → α → Prop) (p w : α → Bool)
    (active : ∀ i j, E i j → xor (w i) (w j) = xor (p i) (p j))
    {i j : α} (path : Relation.ReflTransGen E i j)
    (forced : w i ≠ p i) : w j ≠ p j := by
  induction path with
  | refl => exact forced
  | tail _ edge ih => exact step _ _ _ _ (active _ _ edge) ih

/-- Four equations between two shared pairs. Each factor is a selector
    indicator times a parity failure indicator. -/
def total (r s t u : Bool) : Bool := xor (xor r s) (xor t u)

def first (a b x y : Bool) : Bool :=
  total (x && !(xor a b)) ((!y) && xor a b) (a && xor x y) (b && xor x y)

def second (a b u v : Bool) : Bool :=
  total (u && !(xor a b)) ((!v) && !(xor a b)) (a && xor u v) (b && xor u v)

def last (x y u v : Bool) : Bool :=
  total (u && xor x y) (v && xor x y) (y && xor u v) ((!x) && !(xor u v))

/-- The hidden generator needs only one corner on the final scope.
    The corresponding pair equation is recovered from the other eleven. -/
theorem dependence : ∀ a b x y u v : Bool,
    first a b x y = xor x (xor a b) ∧
    second a b u v = !(xor (xor u v) (xor a b)) ∧
    last x y u v = xor (first a b x y) (second a b u v) := by
  decide

#print axioms propagates
#print axioms dependence

end PairPropagation
