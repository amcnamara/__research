import Std

/-! A Petersen graph with the spoke numbered zero removed.
The rim edges a,b,c,d,e advance by one and the inner edges
p,q,r,s,t advance by two in the same cyclic numbering. -/

namespace OpenedPetersenParity

def allowed (a b c d e p q r s t : Bool) : Bool :=
  !(a && b || b && c || c && d || d && e || e && a) &&
  !(p && r || q && s || r && t || s && p || t && q) &&
  ((a || b) == (t || q)) && ((b || c) == (p || r)) &&
  ((c || d) == (q || s)) && ((d || e) == (r || t))

def odd (a b c d e : Bool) : Bool :=
  a.xor (b.xor (c.xor (d.xor e)))

set_option maxHeartbeats 1000000 in
theorem invariant :
    ∀ a b c d e p q r s t : Bool, allowed a b c d e p q r s t = true →
      odd a b c d e = false ∧ (e || a) = (s || p) := by
  decide +kernel

end OpenedPetersenParity

#print axioms OpenedPetersenParity.invariant
