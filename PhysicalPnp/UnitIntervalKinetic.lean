import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Localization estimates for a normalized wavefunction with values in a
real inner product space, including complex amplitudes. All regularity
hypotheses are local to the unit interval. -/

namespace PhysicalPnp.UnitIntervalKinetic

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H]

/-- Integrated squared speed. The physical prefactor, if present, depends
on the mass and the choice of units. -/
def energy (velocity : ℝ → H) : ℝ := ∫ x in (0:ℝ)..1, ‖velocity x‖^2

theorem energy_nonneg (velocity : ℝ → H) : 0 ≤ energy velocity :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun x => sq_nonneg ‖velocity x‖)

/-- On a normalized unit interval the squared integral of a product is at
most the second factor's squared integral. Integrate the square of the
residual after subtracting the first factor times the product integral. -/
private theorem pairing_le (u v : ℝ → ℝ) (cu : ContinuousOn u (Icc 0 1))
    (cv : ContinuousOn v (Icc 0 1)) (unit : (∫ x in (0:ℝ)..1,u x^2)=1) :
    (∫ x in (0:ℝ)..1,u x*v x) ≤ Real.sqrt (∫ x in (0:ℝ)..1,v x^2) := by
  let a := ∫ x in (0:ℝ)..1,u x*v x
  have hu := (cu.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hv := (cv.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have huv := (cu.mul cv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have square (x : ℝ) : (v x-a*u x)^2 = v x^2-2*a*(u x*v x)+a^2*u x^2 := by ring
  have nn := intervalIntegral.integral_nonneg_of_forall (μ := volume) zero_le_one
    (fun x => sq_nonneg (v x-a*u x))
  simp_rw [square] at nn
  rw [intervalIntegral.integral_add (hv.sub (huv.const_mul (2*a))) (hu.const_mul (a^2)),
    intervalIntegral.integral_sub hv (huv.const_mul (2*a)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,unit] at nn
  change 0 ≤ (∫ x in (0:ℝ)..1,v x^2)-2*a*a+a^2*1 at nn
  apply Real.le_sqrt_of_sq_le
  change a^2 ≤ _
  nlinarith only [nn]

variable [InnerProductSpace ℝ H] (ψ velocity : ℝ → H)
    (state : ContinuousOn ψ (Icc 0 1))
    (speed : ContinuousOn velocity (Icc 0 1))
    (derivative : ∀ x ∈ Ioo 0 1, HasDerivAt ψ (velocity x) x)
    (normalized : (∫ x in (0:ℝ)..1, ‖ψ x‖^2)=1)

section
include state speed derivative normalized

/-- Integrated absolute derivative bounds the change of the probability
density between any two points. The derivative at the endpoints is unused. -/
theorem oscillation {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |‖ψ x‖^2-‖ψ y‖^2| ≤ 2*Real.sqrt (energy velocity) := by
  have full := pairing_le (fun t => ‖ψ t‖) (fun t => ‖velocity t‖) state.norm speed.norm normalized
  have slope : ContinuousOn (fun t => 2*⟪ψ t,velocity t⟫_ℝ) (Icc 0 1) :=
    continuousOn_const.mul (state.inner speed)
  have bound : ContinuousOn (fun t => 2*(‖ψ t‖*‖velocity t‖)) (Icc 0 1) :=
    continuousOn_const.mul (state.norm.mul speed.norm)
  have ordered {a b : ℝ} (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1) :
      |‖ψ b‖^2-‖ψ a‖^2| ≤ 2*Real.sqrt (energy velocity) := by
    have sub := Icc_subset_Icc lo hi
    have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab
      ((state.norm.pow 2).mono sub) (fun t ht =>
        (derivative t ⟨lt_of_le_of_lt lo ht.1,lt_of_lt_of_le ht.2 hi⟩).norm_sq)
      ((slope.mono sub).intervalIntegrable_of_Icc ab)
    calc
      _ = |∫ t in a..b, 2*⟪ψ t,velocity t⟫_ℝ| := congrArg abs fundamental.symm
      _ ≤ ∫ t in a..b, |2*⟪ψ t,velocity t⟫_ℝ| := intervalIntegral.abs_integral_le_integral_abs ab
      _ ≤ ∫ t in a..b, 2*(‖ψ t‖*‖velocity t‖) := by
        apply intervalIntegral.integral_mono_on ab
          ((slope.abs.mono sub).intervalIntegrable_of_Icc ab) ((bound.mono sub).intervalIntegrable_of_Icc ab)
        intro t ht
        simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ ∫ t in (0:ℝ)..1, 2*(‖ψ t‖*‖velocity t‖) :=
        intervalIntegral.integral_mono_interval lo ab hi (Filter.Eventually.of_forall (fun t => by
          exact mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
          (bound.intervalIntegrable_of_Icc zero_le_one)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left full (by norm_num)
  rcases le_total y x with h | h
  · exact ordered hy.1 h hx.2
  · rw [abs_sub_comm]
    exact ordered hx.1 h hy.2

/-- The squared amplitude is bounded uniformly, with free endpoints. -/
theorem pointwise {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖ψ x‖^2 ≤ 1+2*Real.sqrt (energy velocity) := by
  have dens := (state.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have each (y : ℝ) (hy : y ∈ Icc 0 1) :
      ‖ψ x‖^2 ≤ ‖ψ y‖^2+2*Real.sqrt (energy velocity) := by
    have diff := (abs_le.mp (oscillation ψ velocity state speed derivative normalized hx hy)).2
    linarith
  have avg := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
    (dens.add intervalIntegrable_const) each
  rw [intervalIntegral.integral_add dens intervalIntegrable_const,normalized] at avg
  simpa using avg

/-- The supremum ranges over the entire closed unit interval. -/
theorem sup_density :
    (⨆ x : Icc (0:ℝ) 1, ‖ψ x.val‖^2) ≤ 1+2*Real.sqrt (energy velocity) := by
  apply ciSup_le
  exact fun x => pointwise ψ velocity state speed derivative normalized x.property

/-- The overlap of a nonnegative potential with the probability density,
bounded by its unweighted area and the kinetic energy. -/
theorem potential (V : ℝ → ℝ) (continuousV : ContinuousOn V (Icc 0 1))
    (nonnegative : ∀ x ∈ Icc 0 1,0 ≤ V x) :
    (∫ x in (0:ℝ)..1,V x*‖ψ x‖^2) ≤
      (1+2*Real.sqrt (energy velocity))*(∫ x in (0:ℝ)..1,V x) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuousV.mul (state.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one)
    ((continuousV.intervalIntegrable_of_Icc zero_le_one).const_mul _)
  intro x hx
  rw [mul_comm (V x)]
  exact mul_le_mul_of_nonneg_right (pointwise ψ velocity state speed derivative normalized hx)
    (nonnegative x hx)

end

include normalized in
/-- A globally C¹ state can use its ordinary derivative directly. -/
theorem pointwise_C1 (smooth : ContDiff ℝ 1 ψ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖ψ x‖^2 ≤ 1+2*Real.sqrt (energy (deriv ψ)) :=
  pointwise ψ (deriv ψ) smooth.continuous.continuousOn (smooth.continuous_deriv le_rfl).continuousOn
    (fun t _ => (smooth.differentiable le_rfl t).hasDerivAt) normalized hx

include normalized in
theorem potential_C1 (smooth : ContDiff ℝ 1 ψ) (V : ℝ → ℝ)
    (continuousV : ContinuousOn V (Icc 0 1)) (nonnegative : ∀ x ∈ Icc 0 1,0 ≤ V x) :
    (∫ x in (0:ℝ)..1,V x*‖ψ x‖^2) ≤
      (1+2*Real.sqrt (energy (deriv ψ)))*(∫ x in (0:ℝ)..1,V x) :=
  potential ψ (deriv ψ) smooth.continuous.continuousOn (smooth.continuous_deriv le_rfl).continuousOn
    (fun t _ => (smooth.differentiable le_rfl t).hasDerivAt) normalized V continuousV nonnegative

end
end PhysicalPnp.UnitIntervalKinetic
