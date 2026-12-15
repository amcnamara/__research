import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FilteredParityTrajectory

/-- The norm deficit p belongs to the filtered input. L is the
active weight on the actual input. e is the real overlap error. -/
theorem filtered (p L e a w sq : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ p) (hl : 0 ≤ L)
    (overlap : e^2 ≤ L*p)
    (shift : sq ≤ w-(1+a)*p+2*e) :
    sq ≤ w+L/(1+a) := by
  have plus : 0 < 1+a := by linarith
  have young : 2*e ≤ (1+a)*p + L/(1+a) := by
    by_contra! bad
    rcases hn.eq_or_lt with hp|hp
    · subst p
      have eq : e = 0 := by nlinarith
      linarith [div_nonneg hl plus.le]
    · have he : (L/(1+a))*(1+a) = L := by field_simp
      have h2 := mul_lt_mul_of_pos_right bad (mul_pos hp plus)
      nlinarith only [h2, overlap, congrArg (fun b : ℝ => b*p) he,
        sq_nonneg (e-(1+a)*p)]
  linarith

/-- Balance the cheap error and the actual cost error with
the very same scale a on all files. -/
theorem balance (c A a z : ℝ) (hc : 0 < c) (ha : 0 < a)
    (heq : 4*a^2*c = A) (hz : 2*a*c = z) :
    4*a*c = 2*z ∧ A/(1+a) ≤ 2*z ∧ z^2 = c*A := by
  have hp : 0 < 1+a := by linarith
  refine ⟨by linarith, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · rw [← hz, ← heq]
    nlinarith [mul_pos ha hc]
  · rw [← hz, ← heq]
    ring

#print axioms filtered
#print axioms balance
end FilteredParityTrajectory
