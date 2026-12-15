import Std

/- Rounding the small side of a displaced cut to its socket majorities.
   The classification of each suppressed cubic socket graph and the
   irreducibility of the original prism enter through the hypotheses. -/
namespace AuxiliaryPrismCut

theorem round (p u v f b R : Nat)
    (cost : 3*p + 2*v + f + b ≤ 3)
    (near : u ≤ 3*p)
    (moves : R ≤ b + f + u + v)
    (old : R = 0 ∨ 3 ≤ R)
    (trivial : R = 3 → 0 < b)
    (constant : R = 0 → f = u + v) :
    (R = 0 ∧ p + u + v ≤ 1) ∨
    (R = 3 ∧ p + u + v = 0) := by
  omega

#print axioms round

end AuxiliaryPrismCut
