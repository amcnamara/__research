import Std

namespace TernaryResponseCuts

abbrev F := Fin 3

-- Pairing across a removed cell uses one equation on its two difference forms.
theorem splice : ∀ x y u v : F, x+y=u+v →
    ((x-y=u-v ↔ x=u ∧ y=v) ∧ (x-y=v-u ↔ x=v ∧ y=u)) := by
  decide +kernel

-- Smoothing adjacent two-edge cuts can first quotient by the forms
-- on one side and then by the forms on the other side.
theorem oneSidedQuotient (r s both q r' s' both' : Nat)
    (hr : r = r' + q) (hb : both = both' + q) (hs : s' ≤ s) :
    r'+s'+both ≤ r+s+both' := by
  omega

-- rS,rU are the two ranks, and s,u count balanced components.
theorem identity (n m b s u e h rS rU w : Int)
    (a : rS = n+m+e-(s+m-b+u-h))
    (c : rU = n+m+e-(u+n-b+s-h)) (width : w=rS+rU-(n+m)) :
    w=2*b-2*(s+u)+2*h+2*e := by
  omega

theorem simpleCut (b t h w bad other : Nat)
    (width : t+2*h ≤ w) (charge : bad ≤ 6*t) (support : other ≤ 16*h)
    (account : b ≤ bad+other) : b ≤ 8*w := by
  omega

-- Exterior edges, exposed components, irregular degrees,
-- single links in the remaining support and two surviving bundles.
theorem prefixCut (w l t h exposed bad single bundles b : Nat)
    (outgoing : l ≤ 4+2*w) (width : t+2*h ≤ w)
    (hx : exposed ≤ 4*l+2*w) (hb : bad ≤ 6*t)
    (hs : single ≤ 16*h) (hp : bundles ≤ 8)
    (account : b ≤ l + exposed + bad + single + bundles) :
    b ≤ 20*w+28 := by
  omega

-- The two-site example has zero off-diagonal blocks.
theorem pin : ∀ x y : F, x*(x+1)=0 → y*(y-1)=0 →
    ((2*(x+y+1)=0 ↔ x=2 ∧ y=0) ∧ (2*(x+y+1)=1 ↔ x=0 ∧ y=1)) := by
  decide +kernel

#print axioms splice
#print axioms oneSidedQuotient
#print axioms identity
#print axioms simpleCut
#print axioms prefixCut
#print axioms pin

end TernaryResponseCuts
