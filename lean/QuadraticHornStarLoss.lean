import Std.Tactic

/-! Integral, half-integral and zero literal weights on an actual ternary row.
All row prices below are twice the unscaled deficit or excess. -/
namespace QuadraticHornStarLoss

inductive Weight where
  | low | half | high

def units : Weight → Nat
  | .low => 0
  | .half => 1
  | .high => 2

def rowSlack (total : Nat) : Nat :=
  if total ≤ 2 then 2-total else 6-total

/-- In the integral pivot's high bank, four times the probability of unlike
exterior literals fits four times the unscaled row price. -/
theorem highBank (a b : Weight) :
    units a*(2-units b) + (2-units a)*units b ≤
      2*rowSlack (2+units a+units b) := by
  cases a <;> cases b <;> decide

/-- At a half pivot the charge is half the probability of both exterior
literals being true. The integer inequality uses eight probability units. -/
theorem halfBank (a b : Weight) :
    units a*units b ≤ 4*rowSlack (1+units a+units b) := by
  cases a <;> cases b <;> decide

/-- Exact sign balance gives total doubled weight 3s on the s triples.
The local prices sum to 4d-s for the true violating-row count d. -/
theorem balancedSlack (n₀ n₁ n₂ n₃ n₄ n₅ n₆ s : Nat)
    (count : n₀+n₁+n₂+n₃+n₄+n₅+n₆ = s)
    (balance : n₁+2*n₂+3*n₃+4*n₄+5*n₅+6*n₆ = 3*s) :
    s + 2*n₀+n₁+3*n₃+2*n₄+n₅ = 4*(n₃+n₄+n₅+n₆) := by
  omega

/-- With integral weights, excess over one quarter is exactly half the
number of rows with even literal truth. -/
theorem integralDeletion (n₀ n₁ n₂ n₃ s : Nat)
    (count : n₀+n₁+n₂+n₃ = s) (balance : 2*(n₁+2*n₂+3*n₃) = 3*s) :
    s+2*(n₀+n₂) = 4*(n₂+n₃) := by
  omega

end QuadraticHornStarLoss
