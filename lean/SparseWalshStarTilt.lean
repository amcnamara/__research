import Mathlib.Data.Nat.Choose.Basic

/-! Cleared integer bounds for the full 15+15 fair star at two rational tilts. -/
namespace SparseWalshStarTilt

def U : Nat := 100000
def R : Nat := 1000000000

/-- z=Z/U on vulnerable rows in the cheaper bank, v=V/U on each false literal.
    For fixed counts c,d the remaining pairs contribute 1+2v per pair. -/
def term (Z V c d : Nat) : Nat :=
  Nat.choose 15 c * Nat.choose 15 d * Z^(min c d) *
    V^(2*(c+d)) * (U+2*V)^(30-c-d) * U^(45-(c+d+min c d))

def num (Z V : Nat) :=
  ((List.range 16).map fun c =>
    ((List.range 16).map fun d => term Z V c d).sum).sum

def den (V : Nat) := 4^30 * U^45 * V^30

/-- A=a/R, M < 1-b/R, cutoff (45d+960)/(16d).
    Check B+B²/2+B³/3 > cutoff*(A+A²/2+A³/(3(1-A))) + 60*g/(10R). -/
def margin (a b d g : Nat) : Bool :=
  let low := 6*b*R^2 + 3*b^2*R + 2*b^3
  let high := (6*a*R+3*a^2)*(R-a) + 2*a^3
  decide (0 < a ∧ a < R ∧ 0 < b ∧ b < R ∧ 0 < d ∧
    low * (R-a) * (16*d) >
    (45*d+960)*high*R + 36*g*R^2*(R-a)*(16*d))

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem small_edits :
    R * num 99714 100065 < (R-8032315) * den 100065 ∧
    margin (286*10000) 8032315 30000 624 = true := by
  decide +kernel

theorem large_edits :
    R * num 99860 100032 < (R-3938057) * den 100032 ∧
    margin (140*10000) 3938057 18000 150 = true := by
  decide +kernel

#print axioms small_edits
#print axioms large_edits
end SparseWalshStarTilt
