import PhysicalPnp.FoldedPulseTrialDimensionL2
import PhysicalPnp.FoldedPulseCalibration

/-! A fixed orthonormal library with one mode per raw singleton mark. The
mode equal to the rescaled marked potential gives coupling exactly three
quarters. -/
namespace PhysicalPnp.FoldedSAT.Pulse.TrialDimension

open MeasureTheory Set
open scoped InnerProductSpace
open ProbeFiles (Signs word)

noncomputable section

def packet (s : Signs (n+1)) (x : ℝ) : ℂ :=
  (Real.sqrt (3*4^(n+1)) * marked s x : ℝ)

theorem packet_density (s : Signs (n+1)) (x : ℝ) :
    ‖packet s x‖^2 = (3*4^(n+1))*(marked s x)^2 := by
  simp only [packet,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (3:ℝ)*4^(n+1))]

private theorem marked_moment (s : Signs (n+1)) (p : ℕ) (hp : 0<p) :
    (∫ x in (0:ℝ)..1,(marked s x)^p) = 1/(((p:ℝ)+1)*4^(n+1)) := by
  change fileMoment (word s true) p = _
  simpa only [if_true] using fileMoment_eq s true hp

theorem packets_normalized (n : ℕ) : Normalized (@packet n) := by
  intro s
  simp_rw [packet_density]
  rw [intervalIntegral.integral_const_mul,marked_moment s 2 (by decide)]
  norm_num
  field_simp
  ring

theorem packet_coupling (s : Signs (n+1)) : rawCoupling s (packet s)=3/4 := by
  change (∫ x in (0:ℝ)..1,marked s x * ‖packet s x‖^2) = _
  have term (x : ℝ) : marked s x * ‖packet s x‖^2 = (3*4^(n+1))*(marked s x)^3 := by
    rw [packet_density]; ring
  simp_rw [term]
  rw [intervalIntegral.integral_const_mul,marked_moment s 3 (by decide)]
  norm_num
  field_simp
  ring

theorem packet_disjoint {s t : Signs (n+1)} (distinct : s≠t) {x : ℝ} (hx : x∈Icc 0 1) :
    packet s x=0 ∨ packet t x=0 := by
  have apart (u : RobustRibbon.Interval) :
      MixtureProbe.field (word s true) u=0 ∨ MixtureProbe.field (word t true) u=0 := by
    rcases packed_or_endpoint (n+1) u with ⟨a,v,rfl⟩|endpoint
    · by_cases h : a=s
      · exact Or.inr (by simp [MixtureProbe.field_pack,h,distinct])
      · exact Or.inl (by simp [MixtureProbe.field_pack,h])
    · exact Or.inl ((MixtureProbe.field_word ..).trans (at_endpoint _ endpoint))
  have h : marked s x=0 ∨ marked t x=0 := apart ⟨x,hx⟩
  rcases h with h|h
  · left; simp [packet,h]
  · right; simp [packet,h]

theorem packet_memLp (s : Signs (n+1)) : MemLp (packet s) 2 unitVolume := by
  have cont : Continuous (packet s) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_value _))
  apply (memLp_two_iff_integrable_sq_norm cont.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [←intervalIntegral.integral_of_le zero_le_one]
  exact (packets_normalized n s).trans_ne one_ne_zero

def packetLp (s : Signs (n+1)) : SpatialL2 := (packet_memLp s).toLp (packet s)

theorem packetLp_ae (s : Signs (n+1)) : (packetLp s : ℝ→ℂ) =ᵐ[unitVolume] packet s :=
  (packet_memLp s).coeFn_toLp

theorem packets_orthonormal (n : ℕ) : Orthonormal ℂ (@packetLp n) := by
  constructor
  · intro s
    have mass := packets_normalized n s
    have same := integral_congr_ae ((packetLp_ae s).mono (fun x h => congrArg (fun z : ℂ => ‖z‖^2) h))
    rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
      l2_mass,mass] at same
    nlinarith [norm_nonneg (packetLp s)]
  · intro s t distinct
    rw [L2.inner_def]
    calc
      _ = ∫ _ : ℝ,(0:ℂ) ∂unitVolume := by
        apply integral_congr_ae
        filter_upwards [packetLp_ae s,packetLp_ae t,ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) 1)
          measurableSet_Ioc] with x hs ht hx
        rcases packet_disjoint distinct ⟨hx.1.le,hx.2⟩ with zero|zero <;> simp [hs,ht,zero]
      _ = 0 := integral_zero _ _

def select (s : Signs (n+1)) : Coefficients (Signs (n+1)) :=
  ⟨QuantumSearchRegister.mode s,QuantumSearchRegister.mode_norm s⟩

theorem select_state (φ : Signs (n+1) → ℝ → ℂ) (s : Signs (n+1)) : state φ (select s)=φ s := by
  classical
  funext x
  simp [state,select,QuantumSearchRegister.mode,EuclideanSpace.single_apply,ite_smul]

theorem matching_library (n : ℕ) :
    Fintype.card (Signs (n+1)) = 2^(n+1) ∧ Orthonormal ℂ (@packetLp n) ∧
    ∀ s : Signs (n+1),rawCoupling s (state (modes packetLp) (select s))=3/4 := by
  refine ⟨by simp [Signs],packets_orthonormal n,?_⟩
  intro s
  rw [select_state]
  exact (coupling_congr_ae s (packetLp_ae s)).trans (packet_coupling s)

end
end PhysicalPnp.FoldedSAT.Pulse.TrialDimension
