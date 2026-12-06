import Std.Tactic

namespace FirstCubicPermissionThreshold

def corner (a b c : Bool) (u v w : Bool) : Bool :=
  (a == u) && (b == v) && (c == w)

theorem gateResidual : ∀ a b c : Bool,
    (corner a b c true false false ^^ corner a b c false true false ^^
     corner a b c false false true ^^ corner a b c true true true) = (a ^^ b ^^ c) := by
  decide

theorem outputResidual : ∀ a b c : Bool,
    (corner a b c true false false ^^ corner a b c true true false ^^
     corner a b c true false true ^^ corner a b c true true true) = a := by
  decide

/-- B is the rank contributed by the always-required rows. -/
theorem firstComparison (D B k r : Nat) (hd : 2 ≤ D) (offset : B + k = D - D / 2) :
    D / 2 ≤ D - 1 - (B + r) ↔ r < k := by
  omega

#print axioms gateResidual
#print axioms outputResidual
#print axioms firstComparison
end FirstCubicPermissionThreshold
