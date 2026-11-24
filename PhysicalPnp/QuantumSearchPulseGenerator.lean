import PhysicalPnp.QuantumSearchPulseHamiltonian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The concrete finite-dimensional Hamiltonian is diagonal on the address
and acts as the identity on each active address's work register. Its
Schrödinger propagator is the fractional candidate query. -/
namespace PhysicalPnp.QuantumSearchPulse
open QuantumSearchHybrid (State pack)
noncomputable section

variable {X J K : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def hamiltonian (J : Type*) [DecidableEq J] (mark : X→Bool) (energy : ℝ) : Matrix (X×J) (X×J) ℂ :=
  Matrix.diagonal fun p=>if mark p.1 then (energy:ℂ) else 0

omit [Fintype X] [Fintype J] in
theorem hermitian (mark : X→Bool) (energy : ℝ) : (hamiltonian J mark energy).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro p
  cases h : mark p.1 <;> simp [h,IsSelfAdjoint]

/-- The matrix exponential includes the workspace degeneracy explicitly. -/
theorem propagator (mark : X→Bool) (energy duration hbar : ℝ) :
    NormedSpace.exp ℂ ((-Complex.I*(duration:ℂ)/(hbar:ℂ)) • hamiltonian J mark energy) =
      Matrix.diagonal (fun p : X×J=>if mark p.1 then phase (-(energy*duration/hbar)) else 1) := by
  rw [hamiltonian,←Matrix.diagonal_smul,Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext p
  rw [Pi.coe_exp,←Complex.exp_eq_exp_ℂ]
  cases h : mark p.1
  · simp [Pi.smul_apply,h]
  · simp only [Pi.smul_apply,h,if_true,smul_eq_mul,phase,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_mul]
    congr 1
    ring

theorem schrodinger_action (mark : X→Bool) (energy duration hbar : ℝ) (v : State X (EuclideanSpace ℂ J))
    (i : X) (j : J) :
    (NormedSpace.exp ℂ ((-Complex.I*(duration:ℂ)/(hbar:ℂ)) • hamiltonian J mark energy)).mulVec
      (fun p=>v p.1 p.2) (i,j) = pulse mark (-(energy*duration/hbar)) v i j := by
  rw [propagator,Matrix.mulVec_diagonal]
  cases h : mark i <;> simp [pulse,pack,h,PiLp.smul_apply]

variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Full operator norm when the work space has a unit vector and the
candidate projector singles out address i. -/
theorem operator_distance (i : X) (θ : ℝ) (w : K) (unit : ‖w‖=1) :
    ‖(pulse (single i) θ : State X K→ₗᵢ[ℂ]State X K).toContinuousLinearMap-
      ContinuousLinearMap.id ℂ (State X K)‖=chord θ := by
  let L := (pulse (single i) θ : State X K→ₗᵢ[ℂ]State X K).toContinuousLinearMap-
    ContinuousLinearMap.id ℂ (State X K)
  change ‖L‖=_
  apply le_antisymm
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro u
    exact (displacement i θ u).trans_le (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) (norm_nonneg _))
  · let u : State X K := pack fun j=>if j=i then w else 0
    have at_i : u i=w := by simp [u,pack]
    have unorm : ‖u‖=1 := by
      have sq : ‖u‖^2=1 := by
        rw [PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single i]
        · rw [at_i,unit,one_pow]
        · intro j _ ne; simp [u,pack,ne]
        · simp
      nlinarith [norm_nonneg u]
    have bound := L.le_opNorm u
    change ‖pulse (single i) θ u-u‖≤‖L‖*‖u‖ at bound
    simpa only [displacement,at_i,unit,unorm,mul_one] using bound

end
end PhysicalPnp.QuantumSearchPulse
