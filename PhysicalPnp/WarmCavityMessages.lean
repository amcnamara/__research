import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
At fugacity three quarters, the signed binary edge sends a rational function
of the child's true/false odds. In log odds the sharp Lipschitz constant is
one seventh, independent of the unary fields. The correlation-decay approach
for two-state systems is developed by Zhang, Liang and Bai,
*Approximating Partition Functions of Two-State Spin Systems*,
https://arxiv.org/abs/0911.5486 .
-/

namespace PhysicalPnp.WarmCavityMessages

/-- Multiply the parent's true/false odds by this factor for one child.
A positive bond favors equal spins. A negative bond favors opposite spins. -/
def factor {K : Type*} [Field K] (negative : Bool) (r : K) : K :=
  if negative then (4+3*r)/(3+4*r) else (3+4*r)/(4+3*r)

theorem factor_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (negative : Bool) {r : K} (hr : 0 ≤ r) :
    factor negative r = if negative then (1+(3/4)*r)/(3/4+r) else (3/4+r)/(1+(3/4)*r) := by
  have a : 0 < 3+4*r := by positivity
  have b : 0 < 4+3*r := by positivity
  have c : 0 < 3/4+r := by positivity
  have d : 0 < 1+(3/4)*r := by positivity
  cases negative <;> dsimp [factor] <;>
    field_simp [a.ne',b.ne',c.ne',d.ne'] <;> ring

theorem factor_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (negative : Bool) {r : K} (hr : 0 ≤ r) : 0 < factor negative r := by
  cases negative <;> dsimp [factor] <;> positivity

theorem factor_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (negative : Bool) {r : K} (hr : 0 ≤ r) :
    3/4 ≤ factor negative r ∧ factor negative r ≤ 4/3 := by
  cases negative <;> dsimp [factor] <;>
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith

private noncomputable def logStep (x : ℝ) :=
  Real.log (3+4*Real.exp x) - Real.log (4+3*Real.exp x)

private noncomputable def slope (x : ℝ) :=
  7*Real.exp x / ((3+4*Real.exp x)*(4+3*Real.exp x))

private theorem derivative (x : ℝ) : HasDerivAt logStep (slope x) x := by
  have h (a b : ℝ) : HasDerivAt (fun t => a + b*Real.exp t) (b*Real.exp x) x := by
    simpa only [zero_add] using (hasDerivAt_const x a).add ((Real.hasDerivAt_exp x).const_mul b)
  dsimp only [logStep,slope]
  convert ((h 3 4).log (by positivity)).sub ((h 4 3).log (by positivity)) using 1
  field_simp
  ring

private theorem slope_limit (x : ℝ) : ‖slope x‖ ≤ 1/7 := by
  have nonneg : 0 ≤ slope x := by unfold slope; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg,slope,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [sq_nonneg (Real.exp x-1)]

theorem log_contraction (negative : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |Real.log (factor negative r) - Real.log (factor negative s)| ≤ (1/7)*|Real.log r - Real.log s| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (derivative t).hasDerivWithinAt) (fun t _ => slope_limit t)
    (Set.mem_univ (Real.log s)) (Set.mem_univ (Real.log r))
  have positive (t : ℝ) (ht : 0 < t) : logStep (Real.log t) = Real.log (factor false t) := by
    change Real.log (3+4*Real.exp (Real.log t)) - Real.log (4+3*Real.exp (Real.log t)) =
      Real.log ((3+4*t)/(4+3*t))
    rw [Real.exp_log ht,Real.log_div (by positivity) (by positivity)]
  simp only [Real.norm_eq_abs,positive r hr,positive s hs] at h
  cases negative
  · exact h
  · have neg (t : ℝ) (ht : 0 < t) : Real.log (factor true t) = -Real.log (factor false t) := by
      change Real.log ((4+3*t)/(3+4*t)) = -Real.log ((3+4*t)/(4+3*t))
      rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
      ring
    simpa only [neg r hr,neg s hs,neg_sub_neg,abs_sub_comm (Real.log (factor false s))] using h

/-- Uniform oscillation of an outgoing edge, even for unbounded child odds. -/
theorem log_factor_diameter (a : Bool) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |Real.log (factor a r) - Real.log (factor a s)| ≤ 1 := by
  have range (t : ℝ) (ht : 0 ≤ t) : -(1/3) ≤ Real.log (factor a t) ∧ Real.log (factor a t) ≤ 1/3 := by
    have ⟨lo,hi⟩ := factor_range a ht
    have pos := factor_pos a ht
    have upper := Real.log_le_sub_one_of_pos pos
    have lower := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv] at lower
    have invle : (factor a t)⁻¹ ≤ 4/3 := by
      rw [inv_eq_one_div,div_le_div_iff₀ pos (by norm_num)]
      linarith only [lo]
    constructor <;> linarith
  obtain ⟨rl,rh⟩ := range r hr
  obtain ⟨sl,sh⟩ := range s hs
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end PhysicalPnp.WarmCavityMessages
