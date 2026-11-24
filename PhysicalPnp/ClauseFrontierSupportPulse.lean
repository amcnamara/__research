import PhysicalPnp.ClauseFrontierSupportExperiment
import PhysicalPnp.QuantumSearchPulseGenerator
import PhysicalPnp.LeafRotation

/-! Coherent interrogation of a visible binary marginal used directly as the
Hamiltonian, with unit coupling and ℏ = 1. Each pulse sees the same unknown
marginal. The probe, workspace, controls, durations and final readout are
common to both candidates. The cost is the sum of the absolute pulse durations.
Hamiltonian discrimination at fixed strength was studied by Aharonov, Massar
and Popescu, https://arxiv.org/abs/quant-ph/0110004. -/
namespace PhysicalPnp.ClauseFrontierSupportPulse

open QuantumSearchHybrid (State pack)
open QuantumSearchPulse (phase phase_norm chord chord_le_angle action)
open QuantumReadout (yesProbability)
open scoped InnerProductSpace BigOperators
noncomputable section

/-- The parameter is the visible false population. -/
def energy (p : ℝ) (b : Bool) : ℝ := if b then 1-p else p

def generator (p : ℝ) : Matrix Bool Bool ℂ := Matrix.diagonal fun b=>(energy p b:ℂ)

theorem generator_eq (p : ℝ) : generator p=VerifierMaskFlagMeasurement.qubit (1-p) := by
  apply congrArg Matrix.diagonal
  funext b
  cases b <;> simp [energy]

/-- The actual reduced complex density of the guarded formula supplies this generator. -/
theorem density_generator (F : Std.Sat.CNF (Fin n)) :
    generator (ClauseFrontierSupportReadout.Occupancy.falseMass F)=
      ClauseFrontierSupportReadout.Occupancy.density F := by
  rw [generator_eq,ClauseFrontierSupportReadout.Occupancy.density_eq]

theorem propagator (p t : ℝ) :
    NormedSpace.exp ℂ ((-Complex.I*(t:ℂ)) • generator p) =
      Matrix.diagonal (fun b=>phase (-(energy p b*t))) := by
  rw [generator,←Matrix.diagonal_smul,Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext b
  rw [Pi.coe_exp,←Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply,smul_eq_mul,phase,Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring

theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_sub_chord (u v : ℝ) : ‖phase u-phase v‖=chord (u-v) := by
  have split : phase u-phase v=(phase (u-v)-1)*phase v := by
    rw [sub_mul,one_mul,←phase_add,sub_add_cancel]
  rw [split,norm_mul,phase_norm,mul_one]
  rfl

theorem chord_neg (a : ℝ) : chord (-a)=chord a := by
  have sq:=QuantumSearchPulse.chord_sq (-a)
  rw [Real.cos_neg,←QuantumSearchPulse.chord_sq] at sq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

abbrev Register (K : Type*) := State Bool K

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The unitary phase acts only on the visible qubit. The two components
may be different vectors in an arbitrary ancillary Hilbert space. -/
def pulse (p t : ℝ) : Register K →ₗᵢ[ℂ] Register K where
  toFun v := pack fun b=>phase (-(energy p b*t)) • v b
  map_add' u v := by
    ext b
    simp [pack,PiLp.add_apply,smul_add]
  map_smul' c v := by
    ext b
    simp [pack,PiLp.smul_apply,smul_comm (phase _) c]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro b _
    simp [pack,norm_smul]

theorem pulse_apply (p t : ℝ) (v : Register K) (b : Bool) :
    pulse p t v b=phase (-(energy p b*t)) • v b := rfl

/-- On each ancillary coordinate this is exactly the matrix exponential of
the actual visible density acting on the probe qubit. -/
theorem matrix_action {J : Type*} [Fintype J] (p t : ℝ)
    (v : Register (EuclideanSpace ℂ J)) (i : J) (b : Bool) :
    (NormedSpace.exp ℂ ((-Complex.I*(t:ℂ)) • generator p)).mulVec (fun d=>v d i) b =
      pulse p t v b i := by
  rw [propagator,Matrix.mulVec_diagonal]
  rfl

theorem displacement (p q t : ℝ) (v : Register K) :
    ‖pulse p t v-pulse q t v‖=chord ((p-q)*t)*‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change ‖phase (-(energy p b*t)) • v b - phase (-(energy q b*t)) • v b‖^2=_
  rw [←sub_smul,norm_smul,mul_pow,phase_sub_chord]
  have eq : chord (-(energy p b*t) - -(energy q b*t)) = chord ((p-q)*t) := by
    cases b
    · change chord (-(p*t)- -(q*t))=_
      rw [show -(p*t)- -(q*t) = -((p-q)*t) by ring,chord_neg]
    · congr 1
      change -((1-p)*t)- -((1-q)*t)=_
      ring
  rw [eq]
  rfl

variable {W : ℕ→Type*} [∀i,NormedAddCommGroup (W i)] [∀i,InnerProductSpace ℂ (W i)]

/-- Ancillary dimensions may vary between pulses. Each common complex
isometry may mix the probe and its full workspace. -/
structure Schedule (W : ℕ→Type*) [∀i,NormedAddCommGroup (W i)] [∀i,InnerProductSpace ℂ (W i)] where
  duration : ℕ→ℝ
  control : ∀i,Register (W i) →ₗᵢ[ℂ] Register (W (i+1))

def run (P : Schedule W) (p : ℝ) (v : Register (W 0)) : (j : ℕ) → Register (W j)
  | 0=>v
  | j+1=>P.control j (pulse p (P.duration j) (run P p v j))

theorem run_norm (P : Schedule W) (p : ℝ) (v : Register (W 0)) (j : ℕ) : ‖run P p v j‖=‖v‖ := by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [run,LinearIsometry.norm_map,LinearIsometry.norm_map,ih]

theorem hybrid (P : Schedule W) (p q : ℝ) (v : Register (W 0)) (j : ℕ) :
    ‖run P p v j-run P q v j‖≤|p-q| *action P.duration j*‖v‖ := by
  induction j with
  | zero=>simp [run,action]
  | succ j ih=>
    let a:=run P p v j
    let b:=run P q v j
    let t:=P.duration j
    change ‖P.control j (pulse p t a)-P.control j (pulse q t b)‖≤_
    rw [←map_sub,LinearIsometry.norm_map]
    calc
      _ ≤ ‖pulse p t a-pulse p t b‖ + ‖pulse p t b-pulse q t b‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ |p-q| *action P.duration j*‖v‖ + (|p-q| * |t|)*‖v‖ := by
        rw [←map_sub,LinearIsometry.norm_map,displacement,show ‖b‖=‖v‖ from run_norm ..]
        apply add_le_add ih
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [abs_mul] using chord_le_angle ((p-q)*t)
      _ = _ := by rw [action,action,Finset.sum_range_succ]; dsimp [t]; ring

open private born_lipschitz from PhysicalPnp.LeafRotation

/-- Any joint accepting subspace following any common isometric readout. -/
theorem decision_time {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Schedule W) (p q : ℝ) (v : Register (W 0)) (unit : ‖v‖=1) (j : ℕ)
    (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection] :
    |yesProbability S (U (run P p v j))-yesProbability S (U (run P q v j))| ≤ |p-q| *action P.duration j := by
  have obs:=born_lipschitz S (x:=U (run P p v j)) (y:=U (run P q v j))
    (by rw [U.norm_map,run_norm,unit]) (by rw [U.norm_map,run_norm,unit])
  rw [←map_sub,U.norm_map] at obs
  simpa only [unit,mul_one] using obs.trans (hybrid P p q v j)

/-- At fixed coupling, two-sided error at most one third requires inverse-gap
interaction time, independent of workspace size and pulse subdivision. -/
theorem necessary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Schedule W) (p : ℝ) (hp : 0 < p) (v : Register (W 0)) (unit : ‖v‖=1) (j : ℕ)
    (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (no : yesProbability S (U (run P 0 v j))≤1/3)
    (yes : 2/3≤yesProbability S (U (run P p v j))) : 1/(3*p)≤action P.duration j := by
  have delta := (le_abs_self _).trans (decision_time P p 0 v unit j U S)
  rw [sub_zero,abs_of_pos hp] at delta
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [no,yes,delta]

open ClauseFrontierSupportReadout.Occupancy (falseMass)
open TourSwitchClauseRouter.RareSector (formula)

/-- On the matched raw CNF family there are 2^(n+1) hidden settings at
the true value, and zero or one at the false value. -/
theorem guarded_time {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (P : Schedule W) (v : Register (W 0)) (unit : ‖v‖=1) (j : ℕ)
    (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (no : yesProbability S (U (run P (falseMass (formula n false)) v j))≤1/3)
    (yes : 2/3≤yesProbability S (U (run P (falseMass (formula n true)) v j))) :
    (2^(n+1)+1)/3 ≤ action P.duration j := by
  simp only [ClauseFrontierSupportReadout.Occupancy.Pair.mass,Bool.false_eq_true,↓reduceIte] at no yes
  have bound:=necessary P _ (by positivity) v unit j U S no yes
  convert bound using 1
  field_simp

end
end PhysicalPnp.ClauseFrontierSupportPulse
