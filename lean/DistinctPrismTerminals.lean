import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv

namespace DistinctPrismTerminals
open Real Set

/-- Vacancy at an odd level as a function of the sum of log denominators
    one level farther from the observed edge. -/
noncomputable def vac (x : ℝ) := exp x / (1+exp x)

theorem vac_deriv (x : ℝ) : HasDerivAt vac (exp x / (1+exp x)^2) x := by
  have h := (hasDerivAt_exp x).div ((hasDerivAt_exp x).const_add 1) (by positivity)
  convert h using 1
  ring

theorem vac_pos (x : ℝ) : 0 < vac x := by
  unfold vac
  positivity

theorem vac_concave : ConcaveOn ℝ (Ici 0) vac := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici (0:ℝ))
    (fun x _ => (vac_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (vac_deriv x).differentiableAt.differentiableWithinAt)
  intro x hx y _ h
  rw [(vac_deriv x).deriv,(vac_deriv y).deriv]
  have hx' : 0 ≤ x := interior_subset hx
  have ha : 1 ≤ exp x := Real.one_le_exp_iff.mpr hx'
  have hab : exp x ≤ exp y := Real.exp_le_exp.mpr h
  have hh : 1 ≤ exp x * exp y := by
    nlinarith only [ha,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hab)),
      ha.trans hab]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hh)]

/-- Freeze the other four vacancies at a nonnegative product c.
    Linear interpolation in this group gives a lower bound. -/
theorem two_levels (c : ℝ) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ici 0) (fun x => log (1+c*vac x)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := vac_concave.2 hx hy ha hb hab
  have px : 0 < 1+c*vac x := by have := vac_pos x; positivity
  have py : 0 < 1+c*vac y := by have := vac_pos y; positivity
  have m := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+c*vac x ∈ Ioi (0:ℝ) from px) (show 1+c*vac y ∈ Ioi (0:ℝ) from py)
    ha hb hab
  refine m.trans ?_
  simp only [smul_eq_mul] at h ⊢
  have p : 0 < a*(1+c*vac x) + b*(1+c*vac y) := by
    rcases ha.eq_or_lt with h0|hp
    · have : 0 < b := by linarith
      positivity
    · positivity
  apply log_le_log p
  linarith only [mul_le_mul_of_nonneg_left h hc, hab]

#print axioms vac_deriv
#print axioms vac_concave
#print axioms two_levels
end DistinctPrismTerminals
