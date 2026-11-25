import PhysicalPnp.FoldedPulseCalibration
import PhysicalPnp.UnitIntervalKinetic
import PhysicalPnp.FoldedSATProbeFileWork

/-! A spatial coupling available to a normalized wave. The kinetic
energy here is the integral of squared speed in unit interval coordinates.
A fixed coupling to a single narrow tent has an exponential energy cost. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)
open UnitIntervalKinetic (energy)
open Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def coupling (F : Formula n) (ψ : ℝ → H) : ℝ := ∫ x in (0:ℝ)..1, value F x * ‖ψ x‖^2

theorem coupling_le (F : Formula n) (ψ v : ℝ → H) (state : ContinuousOn ψ (Icc 0 1))
    (speed : ContinuousOn v (Icc 0 1)) (diff : ∀ x ∈ Ioo 0 1, HasDerivAt ψ (v x) x)
    (unit : (∫ x in (0:ℝ)..1, ‖ψ x‖^2) = 1) :
    coupling F ψ ≤ (1+2*Real.sqrt (energy v)) * ((models F : ℝ)/(2*4^n)) := by
  rw [←area_eq]
  exact UnitIntervalKinetic.potential ψ v state speed diff unit (value F) (continuous_value F).continuousOn
    (fun x _ => (bounds F x).1)

/-- Every preparation is allowed to use the location of the unique model. -/
theorem singleton_energy (F : Formula n) (one : models F = 1) (ψ v : ℝ → H)
    (state : ContinuousOn ψ (Icc 0 1)) (speed : ContinuousOn v (Icc 0 1))
    (diff : ∀ x ∈ Ioo 0 1, HasDerivAt ψ (v x) x) (unit : (∫ x in (0:ℝ)..1, ‖ψ x‖^2) = 1)
    {θ : ℝ} (observed : θ ≤ coupling F ψ) (signal : 1 ≤ 2*θ*4^n) :
    (2*θ*4^n-1)^2/4 ≤ energy v := by
  have h := observed.trans (coupling_le F ψ v state speed diff unit)
  rw [one,Nat.cast_one,mul_one_div] at h
  have h' := (le_div_iff₀ (by positivity : (0:ℝ) < 2*4^n)).mp h
  have a : 0 ≤ 2*θ*4^n-1 := by linarith
  have b : 2*θ*4^n-1 ≤ 2*Real.sqrt (energy v) := by linarith
  have sq := pow_le_pow_left₀ a b 2
  rw [mul_pow,Real.sq_sqrt (UnitIntervalKinetic.energy_nonneg v)] at sq
  linarith

theorem half_energy (F : Formula n) (one : models F = 1) (ψ : ℝ → H)
    (smooth : ContDiff ℝ 1 ψ) (unit : (∫ x in (0:ℝ)..1, ‖ψ x‖^2) = 1)
    (detected : 1/2 ≤ coupling F ψ) :
    ((4:ℝ)^n-1)^2/4 ≤ energy (deriv ψ) := by
  have bound := singleton_energy F one ψ (deriv ψ) smooth.continuous.continuousOn
    (smooth.continuous_deriv le_rfl).continuousOn (fun x _ => (smooth.differentiable le_rfl x).hasDerivAt)
    unit detected (by simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
  simpa using bound

theorem file_energy (s : ProbeFiles.Signs (n+1)) (ψ : ℝ → H) (smooth : ContDiff ℝ 1 ψ)
    (unit : (∫ x in (0:ℝ)..1, ‖ψ x‖^2) = 1)
    (detected : 1/2 ≤ coupling (RobustWitness.load (ProbeFiles.word s true)).source ψ) :
    (16:ℝ)^n ≤ energy (deriv ψ) := by
  have lower := half_energy _ (by simpa using file_models s true) ψ smooth unit detected
  rw [ProbeFiles.names,pow_succ (4:ℝ) n] at lower
  have power := one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4)
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(4:ℝ)^n)
    (show 2*(4:ℝ)^n ≤ 4^n*4-1 by linarith) 2
  have same : ((4:ℝ)^n)^2 = 16^n := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  rw [mul_pow,same] at sq
  linarith

/-- An energy ceiling polynomial in the original raw length fails even
if the detector can choose its preparation separately for each file. -/
theorem no_polynomial_energy (p : Polynomial ℕ) (start : ℕ) :
    ∃ n > start, ∀ (s : ProbeFiles.Signs (n+1)) (ψ : ℝ → H), ContDiff ℝ 1 ψ →
      (∫ x in (0:ℝ)..1, ‖ψ x‖^2) = 1 →
      1/2 ≤ coupling (RobustWitness.load (ProbeFiles.word s true)).source ψ →
      ((p.eval (ProbeFiles.word s true).length : ℕ) : ℝ) < energy (deriv ψ) := by
  let size : Polynomial ℕ := 20*(Polynomial.X+2)^2
  obtain ⟨n,beyond,large⟩ := OraclePhysical.fresh_length (p.comp size) start
  have threshold : p.eval (20*(n+2)^2) < 2^n := by simpa [size,Polynomial.eval_comp] using large
  refine ⟨n,beyond,fun s ψ smooth unit detect => ?_⟩
  have short := MachineReduction.mono p ((ProbeFiles.length s true).le.trans (Probe.width_bound n))
  have big : ((p.eval (ProbeFiles.word s true).length : ℕ) : ℝ) < (16:ℝ)^n := by
    exact_mod_cast (short.trans_lt threshold).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 16) n)
  exact big.trans_le (file_energy s ψ smooth unit detect)

end
end PhysicalPnp.FoldedSAT.Pulse
