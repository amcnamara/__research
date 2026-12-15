import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Scalar and ledger steps in the cut reduction, once conditional entropy
and the external AND lower bound are supplied. -/

namespace CappedCubicAND

theorem orthogonal {d : ℕ} (even : d = 2*(d/2)) (large : 8 ≤ d) :
    21*d^2 ≤ 64*((d-1)*(d/2-1)) := by
  have h : 4 ≤ d/2 := by omega
  have e : d - 1 + 1 = d := by omega
  have f : d/2 - 1 + 1 = d/2 := by omega
  nlinarith [Nat.mul_le_mul h h]

theorem direct {C T m L p : ℝ} (mass : 21/128 ≤ p)
    (positive : 0 ≤ T) (lower : m*L ≤ T) (source : p*T ≤ C) :
    128*C ≥ 21*m*L := by
  have a := mul_le_mul_of_nonneg_right mass positive
  linear_combination 21*lower + 128*a + 128*source

theorem returnCharge {C T m L p Q : ℝ} (mass : 21/128 ≤ p)
    (positive : 0 ≤ T) (lower : m*L ≤ Q)
    (both : Q ≤ 2*T) (source : p*T ≤ C) :
    256*C ≥ 21*m*L := by
  have a := mul_le_mul_of_nonneg_right mass positive
  linear_combination 21*lower + 21*both + 256*a + 256*source

-- f i is the conditional entropy of the current message, given
-- the receiver and the first i reference blocks in the chosen order.
theorem chargeBlocks (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (f i - f (i+1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    linarith

-- First extend the receiver by spectator registers. Both end terms
-- decrease by strong subadditivity when conditioning on more registers.
theorem spectators {B Br BR Bsr : ℝ} (left : Br ≤ B) (right : Bsr ≤ BR) :
    Br-BR ≤ B-Bsr := by linarith

end CappedCubicAND
#print axioms CappedCubicAND.orthogonal
#print axioms CappedCubicAND.direct
#print axioms CappedCubicAND.returnCharge
#print axioms CappedCubicAND.chargeBlocks
#print axioms CappedCubicAND.spectators
