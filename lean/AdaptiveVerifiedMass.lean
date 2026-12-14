import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AdaptiveVerifiedMass

/-- Combine possibly different conditional errors in the unnormalized
    amplitudes of all histories, including hidden random choices. -/
theorem sumBranches {H : Type*} [Fintype H] (x y e : H → ℝ)
    (hx : ∀ h, 0 ≤ x h) (ht : ∀ h, x h ≤ y h + e h) :
    Real.sqrt (∑ h, x h ^ 2) ≤
      Real.sqrt (∑ h, y h ^ 2) + Real.sqrt (∑ h, e h ^ 2) := by
  have h1 : (∑ h, x h ^ 2) ≤ ∑ h, (y h + e h) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hx i) (ht i) 2
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y e
  have hy : 0 ≤ ∑ h, y h ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  have he : 0 ≤ ∑ h, e h ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hr : (∑ h, (y h + e h) ^ 2) =
      (∑ h, y h ^ 2) + (∑ h, e h ^ 2) + 2 * (∑ h, y h * e h) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith [Real.sq_sqrt hy, Real.sq_sqrt he]

theorem verifiedMass (p q err : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : Real.sqrt p ≤ Real.sqrt q + err) :
    (max 0 (Real.sqrt p - err)) ^ 2 ≤ q ∧ (err ≤ Real.sqrt p / 2 → p / 4 ≤ q) := by
  have hm := max_le (Real.sqrt_nonneg q) (show Real.sqrt p - err ≤ Real.sqrt q by linarith)
  constructor
  · exact (pow_le_pow_left₀ (le_max_left _ _) hm 2).trans_eq (Real.sq_sqrt hq)
  intro half
  have hs : Real.sqrt p / 2 ≤ Real.sqrt q := by linarith
  have hh := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg p) (show (0:ℝ) ≤ 2 by norm_num)) hs 2
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

#print axioms sumBranches
#print axioms verifiedMass
end AdaptiveVerifiedMass
