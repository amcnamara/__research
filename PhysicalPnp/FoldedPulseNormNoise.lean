import PhysicalPnp.FoldedPulsePowerMean
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Uniform waveform noise on the folded pulse. The readout takes the
real, absolute power mean with respect to unit Lebesgue volume on the
closed unit interval. The waveform may take either sign. An independent
additive error acts on the final scalar after taking the root. -/

namespace PhysicalPnp.FoldedSAT.Pulse

open MeasureTheory Set
open scoped ENNReal
open RobustWitness (Formula)
noncomputable section

abbrev unitVolume : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private theorem unit_mass : unitVolume univ=1 := by
  simp [unitVolume,Real.volume_Icc]

local instance : IsProbabilityMeasure unitVolume := ⟨unit_mass⟩

def waveMean (g : ℝ→ℝ) (p : ℕ) : ℝ := (∫ x in (0:ℝ)..1, |g x|^p)^((p:ℝ)⁻¹)

theorem waveMean_eq_norm {g : ℝ→ℝ} {p : ℕ} (hp : 0<p) (hg : MemLp g p unitVolume) :
    waveMean g p=(eLpNorm g p unitVolume).toReal := by
  rw [waveMean,intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc,
    hg.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p)]
  simp only [ENNReal.toReal_natCast,Real.norm_eq_abs,Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _) _)]

theorem waveMean_triangle {g f : ℝ→ℝ} {p : ℕ} (hp : 0<p)
    (hg : MemLp g p unitVolume) (hf : MemLp f p unitVolume) :
    |waveMean g p-waveMean f p|≤waveMean (g-f) p := by
  letI : Fact (1≤(p:ℝ≥0∞)):=⟨by exact_mod_cast hp⟩
  have bound:=abs_norm_sub_norm_le (hg.toLp g) (hf.toLp f)
  rw [←MemLp.toLp_sub,Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp] at bound
  rwa [waveMean_eq_norm hp hg,waveMean_eq_norm hp hf,waveMean_eq_norm hp (hg.sub hf)]

theorem waveMean_ae_bound {g : ℝ→ℝ} {p : ℕ} (hp : 0<p) (hg : MemLp g p unitVolume)
    {ε : ℝ} (hε : 0≤ε) (noise : ∀ᵐ x ∂unitVolume, |g x|≤ε) : waveMean g p≤ε := by
  have h : eLpNorm g p unitVolume≤eLpNorm (fun _ : ℝ=>ε) p unitVolume :=
    eLpNorm_mono_ae_real (by simpa only [Real.norm_eq_abs] using noise)
  rw [eLpNorm_const' ε (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p),unit_mass,
    ENNReal.one_rpow,mul_one,Real.enorm_eq_ofReal hε] at h
  rw [waveMean_eq_norm hp hg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hε)

private theorem wave_memLp {g : ℝ→ℝ} (p : ℕ) (hg : ContinuousOn g (Icc 0 1)) :
    MemLp g p unitVolume := by
  obtain ⟨C,high⟩:=bddAbove_def.mp (isCompact_Icc.bddAbove_image hg.norm)
  exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx=>high _ ⟨x,hx,rfl⟩)

/-- The constant one in the uniform-error estimate holds for every
positive integer power, independently of the input formula or its order. -/
theorem waveMean_stable {g f : ℝ→ℝ} {p : ℕ} (hp : 0<p)
    (hg : ContinuousOn g (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    {ε : ℝ} (noise : ∀x∈Icc (0:ℝ) 1, |g x-f x|≤ε) :
    |waveMean g p-waveMean f p|≤ε := by
  have hε:0≤ε:=(abs_nonneg _).trans (noise 0 ⟨le_rfl,zero_le_one⟩)
  have lhs:=wave_memLp p hg
  have rhs:=wave_memLp p hf
  exact (waveMean_triangle hp lhs rhs).trans (waveMean_ae_bound hp (lhs.sub rhs) hε
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx=>noise x hx))

theorem waveMean_const (c : ℝ) {p : ℕ} (hp : 0<p) : waveMean (fun _=>c) p=|c| := by
  rw [waveMean_eq_norm hp (wave_memLp _ continuousOn_const),eLpNorm_const' c
    (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p),unit_mass,ENNReal.one_rpow,mul_one,
    toReal_enorm,Real.norm_eq_abs]

/-- Constant waveforms attain the uniform-error bound at every amplitude. -/
theorem attained (ε : ℝ) {p : ℕ} (hp : 0<p) :
    |waveMean (fun _=>ε) p-waveMean (fun _=>0) p|=|ε| := by
  simp [waveMean_const _ hp]

theorem waveMean_value (F : Formula n) (p : ℕ) : waveMean (value F) p=powerMean F p := by
  unfold waveMean powerMean
  simp_rw [abs_of_nonneg (bounds F _).1]

theorem noisy_scalar {F : Formula n} {p : ℕ} (hp : 0<p) (g : ℝ→ℝ)
    (hg : ContinuousOn g (Icc 0 1)) {r ε η : ℝ}
    (wave : ∀x∈Icc (0:ℝ) 1,|g x-value F x|≤ε) (readout : |r-waveMean g p|≤η) :
    |r-powerMean F p|≤ε+η := by
  have stable:=waveMean_stable hp hg (continuous_value F).continuousOn wave
  rw [waveMean_value] at stable
  exact (abs_sub_le _ (waveMean g p) _).trans (by linarith)

theorem noisy_read {F : Formula n} (g : ℝ→ℝ) (r : ℝ) (hg : ContinuousOn g (Icc 0 1))
    {ε η : ℝ} (wave : ∀x∈Icc (0:ℝ) 1,|g x-value F x|≤ε)
    (readout : |r-waveMean g (order n)|≤η) (budget : ε+η<1/4) :
    1/4<r ↔ ∃s,F.eval s=true := by
  have err:=noisy_scalar (order_pos n) g hg wave readout
  obtain ⟨lo,hi⟩:=abs_le.mp err
  rw [←models_pos]
  have gap:=mean_gap F
  split at gap
  · rename_i pos
    exact iff_of_true (by linarith) pos
  · rename_i no
    exact iff_of_false (by linarith) no

theorem noisy_raw_read (w : Word) (g : ℝ→ℝ) (r : ℝ) (hg : ContinuousOn g (Icc 0 1))
    (wave : ∀x∈Icc (0:ℝ) 1, |g x-value (RobustWitness.load w).source x|≤1/16)
    (readout : |r-waveMean g (order (RobustWitness.load w).names)|≤1/16) :
    1/4<r ↔ HistoryCNF.BinarySAT w :=
  (noisy_read g r hg wave readout (by norm_num)).trans (RobustWitness.load_sat w)

end
end PhysicalPnp.FoldedSAT.Pulse
