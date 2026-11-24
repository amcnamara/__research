import PhysicalPnp.ClauseFrontierSupportPulse

/-! One calibrated Ramsey interrogation of the two possible marginal
Hamiltonians. A balanced input gives both energies equal amplitude and
a fixed output projector tests the phase accumulated relative to the NO law.
Ramsey's separated-field experiment is described in
https://doi.org/10.1103/PhysRev.78.695. -/
namespace PhysicalPnp.ClauseFrontierSupportPulse

open QuantumSearchHybrid (pack)
open QuantumSearchPulse (phase)
open QuantumReadout (yesProbability)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- The same input qubit for every source and reference Hamiltonian. -/
def balanced : Register ℂ := pack fun _=>(Real.sqrt (1/2):ℂ)

private theorem balanced_cell (b : Bool) : ‖balanced b‖^2=1/2 := by
  change ‖((Real.sqrt (1/2):ℝ):ℂ)‖^2=_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]

theorem balanced_unit : ‖balanced‖=1 := by
  have sq : ‖balanced‖^2=1 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_bool,balanced_cell,balanced_cell]
    norm_num
  nlinarith only [sq,norm_nonneg balanced]

theorem conj_phase (a : ℝ) : conj (phase a)=phase (-a) := by
  unfold phase
  rw [←Complex.exp_conj]
  simp

theorem cell_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a b : ℝ) (x : K) :
    ⟪phase a • x,phase b • x⟫_ℂ = phase (b-a)*((‖x‖^2:ℝ):ℂ) := by
  rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,conj_phase,
    ←mul_assoc,←phase_add,Complex.ofReal_pow]
  rw [show -a+b=b-a by ring]
  rfl

/-- On the common balanced input the two candidate outputs have the real
overlap cos((p−q)t) at all interrogation times. -/
theorem ramsey_overlap (p q t : ℝ) :
    ⟪pulse q t balanced,pulse p t balanced⟫_ℂ=(Real.cos ((p-q)*t):ℂ) := by
  rw [PiLp.inner_apply,Fintype.sum_bool]
  simp only [pulse_apply,cell_inner,balanced_cell]
  change phase (-((1-p)*t) - -((1-q)*t))*((1/2:ℝ):ℂ)+
    phase (-(p*t) - -(q*t))*((1/2:ℝ):ℂ) = _
  rw [show -((1-p)*t) - -((1-q)*t)=(p-q)*t by ring,
    show -(p*t) - -(q*t)= -((p-q)*t) by ring]
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    ←Complex.ofReal_cos,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

/-- Project onto the orthogonal complement of the calibrated reference state. -/
def ramsey (q t : ℝ) : Submodule ℂ (Register ℂ) := (ℂ ∙ pulse q t balanced)ᗮ

theorem ramsey_rate (p q t : ℝ) :
    yesProbability (ramsey q t) (pulse p t balanced)=(Real.sin ((p-q)*t))^2 := by
  let ref:=pulse q t balanced
  let v:=pulse p t balanced
  have unitRef : ‖ref‖=1 := (LinearIsometry.norm_map ..).trans balanced_unit
  have unit : ‖v‖=1 := (LinearIsometry.norm_map ..).trans balanced_unit
  have prob : yesProbability (ℂ ∙ ref) v=(Real.cos ((p-q)*t))^2 := by
    change ‖(((ℂ ∙ ref).orthogonalProjection v : Register ℂ))‖^2=_
    rw [Submodule.orthogonalProjection_unit_singleton ℂ unitRef,norm_smul,unitRef,mul_one,
      show ⟪ref,v⟫_ℂ = (Real.cos ((p-q)*t):ℂ) from ramsey_overlap ..,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have parts:=Submodule.norm_sq_eq_add_norm_sq_projection v (ℂ ∙ ref)
  change ‖v‖^2=yesProbability (ℂ ∙ ref) v+yesProbability (ramsey q t) v at parts
  rw [unit,one_pow,prob] at parts
  linarith only [parts,Real.sin_sq_add_cos_sq ((p-q)*t)]

/-- A known positive false mass fixes the duration in advance. Both possible
readings use the same duration and the same output projector. -/
def ramseyTime (p : ℝ) : ℝ := Real.pi/(2*p)

theorem ramsey_perfect (p : ℝ) (hp : 0<p) :
    yesProbability (ramsey 0 (ramseyTime p)) (pulse 0 (ramseyTime p) balanced)=0 ∧
    yesProbability (ramsey 0 (ramseyTime p)) (pulse p (ramseyTime p) balanced)=1 := by
  have shift : p*ramseyTime p=Real.pi/2 := by unfold ramseyTime; field_simp; ring
  simp [ramsey_rate,shift]

open ClauseFrontierSupportReadout.Occupancy (falseMass)
open TourSwitchClauseRouter.RareSector (formula)

/-- One ideal coherent pulse perfectly distinguishes the actual pair. -/
theorem guarded_ramsey (n : ℕ) (t : ℝ) (clock : t=Real.pi*(2^(n+1)+1)/2) :
    yesProbability (ramsey 0 t) (pulse (falseMass (formula n false)) t balanced)=0 ∧
      yesProbability (ramsey 0 t) (pulse (falseMass (formula n true)) t balanced)=1 := by
  simp only [ClauseFrontierSupportReadout.Occupancy.Pair.mass,Bool.false_eq_true,↓reduceIte]
  have timing : t=ramseyTime (1/((2:ℝ)^(n+1)+1)) := by
    rw [clock,ramseyTime]
    field_simp
  rw [timing]
  exact ramsey_perfect _ (by positivity)

end
end PhysicalPnp.ClauseFrontierSupportPulse
