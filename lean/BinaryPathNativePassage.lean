import Std

namespace BinaryPathNativePassage

/-- The actual mixed star pays one extra exactly when both selected lanes are false. -/
theorem mixed_minimum (p : Nat) (a b : Bool) :
    min (p + a.toNat) (p + b.toNat) = p + (a && b).toNat := by
  cases a <;> cases b <;> simp <;> omega

/-- Costs of the ten classical binary clauses after the fresh bit is optimized. -/
theorem ten_clause_minimum : ∀ j : Fin 4,
    let n := j.val
    let pairs := n * (n - 1) / 2
    min (4 - n + pairs) (6 - 2*n + pairs) = 3 + (if n = 0 then 1 else 0) := by
  decide

/-- In units of one failure, an old gap of g survives rounding of the threshold.
    Both margins exceed one quarter g for g ≥ 4, including odd g. -/
theorem rounded_gap (g : Nat) (large : 4 ≤ g) :
    g ≤ 4 * (g / 2) ∧ g ≤ 4 * (g - g / 2 - 1) := by
  omega

/-- Extract a bound on original failures even if the fresh clause bits, pivots
    and private gadgets were chosen adversarially in a passing physical word. -/
theorem decode_any_word (base clauses old auxiliary target scale observed cutoff : Nat)
    (rowFloor : 3 * clauses + old ≤ auxiliary)
    (wordFloor : scale * (base + 2*auxiliary) ≤ observed)
    (bracket : cutoff ≤ scale * (base + 2*(3*clauses + target) + 2))
    (pass : observed < cutoff) : old ≤ target := by
  by_cases hle : old ≤ target
  · exact hle
  have h : base + 2*(3*clauses + target) + 2 ≤ base + 2*auxiliary := by omega
  exact False.elim ((Nat.not_lt_of_ge
    (Nat.le_trans bracket (Nat.le_trans (Nat.mul_le_mul_left scale h) wordFloor))) pass)

#print axioms mixed_minimum
#print axioms ten_clause_minimum
#print axioms rounded_gap
#print axioms decode_any_word
end BinaryPathNativePassage
