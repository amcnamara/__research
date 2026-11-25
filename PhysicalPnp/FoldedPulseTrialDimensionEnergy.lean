import PhysicalPnp.FoldedPulseTrialDimensionL2
import PhysicalPnp.IntervalVariationalEnergy

/-! The existing free-endpoint variational model, restricted to smooth
normalized states contained in one complex trial subspace. -/
namespace PhysicalPnp.FoldedSAT.Pulse.TrialDimension

open MeasureTheory Set
open ProbeFiles (Signs)
open IntervalVariationalEnergy (State)

noncomputable section

def wave (u : State) (x : ℝ) : ℂ := (u.amplitude x : ℂ)

private theorem wave_mass (u : State) : (∫ x in (0:ℝ)..1,‖wave u x‖^2)=1 := by
  simpa only [wave,Complex.norm_real] using u.normalized

theorem wave_memLp (u : State) : MemLp (wave u) 2 unitVolume := by
  have cont : Continuous (wave u) := Complex.continuous_ofReal.comp u.smooth.continuous
  apply (memLp_two_iff_integrable_sq_norm cont.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [←intervalIntegral.integral_of_le zero_le_one]
  exact (wave_mass u).trans_ne one_ne_zero

def waveLp (u : State) : SpatialL2 := (wave_memLp u).toLp (wave u)

theorem waveLp_ae (u : State) : (waveLp u : ℝ→ℂ) =ᵐ[unitVolume] wave u := (wave_memLp u).coeFn_toLp

theorem waveLp_unit (u : State) : ‖waveLp u‖=1 := by
  have mass := integral_congr_ae ((waveLp_ae u).mono (fun x h => congrArg (fun z : ℂ => ‖z‖^2) h))
  rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
    l2_mass,wave_mass] at mass
  nlinarith [norm_nonneg (waveLp u)]

theorem waveLp_coupling (s : Signs (n+1)) (u : State) :
    rawCoupling s (waveLp u : ℝ→ℂ)=IntervalVariationalEnergy.interaction (marked s) u := by
  rw [coupling_congr_ae s (waveLp_ae u)]
  simp only [rawCoupling,coupling,IntervalVariationalEnergy.interaction,marked,wave,Complex.norm_real]

def admissible (P : Submodule ℂ SpatialL2) := {u : State | waveLp u∈P}

def restrictedGround (κ : ℝ) (P : Submodule ℂ SpatialL2) (s : Signs (n+1)) :=
  sInf ((IntervalVariationalEnergy.trial κ (marked s)) '' admissible P)

/-- A common finite-dimensional complex subspace is used on every raw
input. The criterion is on the infimum of the original real C¹ trial
energies, allowing nonattained infima. -/
theorem restricted_dimension (n : ℕ) (P : Submodule ℂ SpatialL2) [FiniteDimensional ℂ P]
    (κ θ : ℝ) (kinetic : 0≤κ) (inhabited : (admissible P).Nonempty)
    (low : ∀ s : Signs (n+1),restrictedGround κ P s ≤ -θ) :
    θ*(2:ℝ)^(n+1) ≤ Module.finrank ℂ P := by
  have tuned (q : ℝ) (smaller : q<θ) (s : Signs (n+1)) :
      ∃ v : P,‖v‖=1 ∧ q ≤ rawCoupling s (v.val : ℝ→ℂ) := by
    obtain ⟨_,⟨u,member,rfl⟩,near⟩ := exists_lt_of_csInf_lt (inhabited.image _)
      ((low s).trans_lt (neg_lt_neg smaller))
    refine ⟨⟨waveLp u,member⟩,waveLp_unit u,?_⟩
    rw [waveLp_coupling]
    unfold IntervalVariationalEnergy.trial at near
    linarith [mul_nonneg kinetic (UnitIntervalKinetic.energy_nonneg (deriv u.amplitude))]
  by_contra! insufficient
  have pos : 0<(2:ℝ)^(n+1) := by positivity
  let fraction : ℝ := (Module.finrank ℂ P : ℝ)/(2:ℝ)^(n+1)
  have below : fraction<θ := (div_lt_iff₀ pos).mpr (by linarith)
  have bound := subspace_dimension n P ((fraction+θ)/2) (tuned _ (by linarith))
  have h : (fraction+θ)/2 ≤ fraction := (le_div_iff₀ pos).mpr bound
  linarith

theorem restricted_quarter (n : ℕ) (P : Submodule ℂ SpatialL2) [FiniteDimensional ℂ P]
    (κ : ℝ) (kinetic : 0≤κ)
    (low : ∀ s : Signs (n+1),restrictedGround κ P s ≤ -(1/4)) :
    2^(n+1) ≤ 4*Module.finrank ℂ P := by
  have inhabited : (admissible P).Nonempty := by
    by_contra empty
    have base := low (fun _ => false)
    rw [restrictedGround,Set.not_nonempty_iff_eq_empty.mp empty,Set.image_empty,Real.sInf_empty] at base
    norm_num at base
  have required := restricted_dimension n P κ (1/4) kinetic inhabited low
  exact_mod_cast (by linarith : (2:ℝ)^(n+1) ≤ 4*(Module.finrank ℂ P:ℝ))

end
end PhysicalPnp.FoldedSAT.Pulse.TrialDimension
