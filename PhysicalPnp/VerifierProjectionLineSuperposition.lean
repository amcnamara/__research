import PhysicalPnp.VerifierProjectionLineCleanInterface

/-! A fixed public file and a coherent private register. The physical
observable is the one-site flag projector on the compute–copy–uncompute
circuit. Distinct masks retain distinct full output configurations. -/
namespace PhysicalPnp.VerifierProjectionLine.Superposition

open QuantumSearchRegister (mode)
open ReversibleLine.Quantum (detector)
open scoped BigOperators InnerProductSpace

attribute [local irreducible] BinarySATMembership.verifier

noncomputable section

private theorem orthogonal_mass {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (e : I→A) (inj : Function.Injective e) (a : I→ℂ) :
    ‖∑i,a i • mode (e i)‖^2=∑i,‖a i‖^2 := by
  have ortho : Orthonormal ℂ (fun i=>mode (e i)) :=
    (EuclideanSpace.orthonormal_single (ι:=A) (𝕜:=ℂ)).comp e inj
  have h := ortho.inner_sum a a Finset.univ
  simp only [inner_self_eq_norm_sq_to_K,RCLike.conj_mul,←Complex.ofReal_pow,
    ←Complex.ofReal_sum] at h
  exact_mod_cast h

abbrev Mask (n : ℕ) := Fin n→Bool
abbrev H (n : ℕ) := QuantumSiteAlgebra.H (Fin (slots n)) (Alphabet×Bool)

local instance : DecidableEq (Alphabet×Bool) := Classical.decEq _

def unitary (n : ℕ) : (Module.End ℂ (H n))ˣ :=
  QuantumCausalCircuit.totalUnit (ReversibleLine.Quantum.layers _ (Clean.gates n) (Clean.resources n).1)

def projector (n : ℕ) : Module.End ℂ (H n) := detector (origin n) Prod.snd

theorem projector_site (n : ℕ) :
    projector n ∈ (QuantumCausalFiles.cells (slots n) (Alphabet×Bool)).algebra {origin n} :=
  ReversibleLine.Quantum.detector_local _ (Finset.mem_singleton_self _) _

theorem projector_square (n : ℕ) : projector n * projector n=projector n :=
  ReversibleLine.Quantum.detector_square _ _

private def label (x : Word) (m : Mask x.length) (b : Bool) := Clean.prepared x (List.ofFn m) b

private theorem label_injective (x : Word) (bits : Mask x.length→Bool) :
    Function.Injective (fun m=>label x m (bits m)) := by
  intro m l eq
  apply genuine_injective x
  apply congrArg (VerifierProjectionLine.evolution x.length)
  funext j
  exact congrArg (fun s : Clean.State x.length=>(s j).1) eq

private theorem flag_label (x : Word) (m : Mask x.length) (b : Bool) :
    (label x m b (origin x.length)).2=b := rfl

private def accept (x : Word) (m : Mask x.length) := BinarySATVerifier.accepts x (List.ofFn m)

private theorem gate_label (x : Word) (m : Mask x.length) :
    (unitary x.length : Module.End ℂ _) (mode (label x m false))=mode (label x m (accept x m)) := by
  have bit : (false ^^ read x (List.ofFn m))=accept x m :=
    (Bool.false_xor _).trans (read_eq x (List.ofFn m) (by simp))
  unfold unitary label
  calc
    _ = mode (Clean.prepared x (List.ofFn m) (false ^^ read x (List.ofFn m))) :=
      Clean.basis x (List.ofFn m) false
    _ = _ := congrArg (fun b=>mode (Clean.prepared x (List.ofFn m) b)) bit

/-- The complete private register can have arbitrary complex amplitudes. -/
def state (x : Word) (a : Mask x.length→ℂ) : H x.length :=
  ∑m,a m • mode (label x m false)

theorem state_mass (x : Word) (a : Mask x.length→ℂ) : ‖state x a‖^2=∑m,‖a m‖^2 :=
  orthogonal_mass _ (label_injective x (fun _=>false)) a

theorem evolve (x : Word) (a : Mask x.length→ℂ) :
    (unitary x.length : Module.End ℂ _) (state x a)=
      ∑m,a m • mode (Clean.prepared x (List.ofFn m) (BinarySATVerifier.accepts x (List.ofFn m))) := by
  simp only [state,map_sum,map_smul,gate_label]
  rfl

theorem output_mass (x : Word) (a : Mask x.length→ℂ) :
    ‖(unitary x.length : Module.End ℂ _) (state x a)‖^2=‖state x a‖^2 := by
  rw [evolve,state_mass]
  exact orthogonal_mass _ (label_injective x (accept x)) a

private theorem projected_state (x : Word) (a : Mask x.length→ℂ) :
    projector x.length ((unitary x.length : Module.End ℂ _) (state x a))=
      ∑m,(if accept x m then a m else 0) • mode (label x m (accept x m)) := by
  rw [evolve]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro m _
  change a m • detector (origin x.length) Prod.snd (mode (label x m (accept x m)))=_
  rw [ReversibleLine.Quantum.detector_basis,flag_label]
  cases accept x m <;> simp

/-- The measured flag depends only on the total mass of compatible private
masks. No tensor-product assumption on their amplitudes occurs here. -/
theorem born_amplitudes (x : Word) (a : Mask x.length→ℂ) :
    ‖projector x.length ((unitary x.length : Module.End ℂ _) (state x a))‖^2=
      ∑m,if BinarySATVerifier.accepts x (List.ofFn m) then ‖a m‖^2 else 0 := by
  rw [projected_state,orthogonal_mass _ (label_injective x (accept x))]
  apply Finset.sum_congr rfl
  intro m _
  change ‖if accept x m then a m else 0‖^2=if accept x m then ‖a m‖^2 else 0
  cases accept x m <;> simp

def amplitude (n : ℕ) : ℂ := (((Real.sqrt ((2:ℝ)^n))⁻¹:ℝ):ℂ)

theorem amplitude_mass (n : ℕ) : ‖amplitude n‖^2=1/(2:ℝ)^n := by
  simp only [amplitude,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,one_div]
  rw [Real.sq_sqrt (by positivity)]

/-- Each of the 2^|x| private masks gets the same amplitude. All public
and auxiliary cells use the original loader for this particular x. -/
def input (x : Word) : H x.length := state x (fun _=>amplitude x.length)

theorem input_norm (x : Word) : ‖input x‖=1 := by
  have sq : ‖input x‖^2=1 := by
    rw [input,state_mass]
    simp [amplitude_mass,Fintype.card_fun,Mask]
  nlinarith [norm_nonneg (input x)]

def born (x : Word) : ℝ :=
  ‖projector x.length ((unitary x.length : Module.End ℂ _) (input x))‖^2

/-- The expectation of the local projector in the evolved normalized state. -/
theorem expectation (x : Word) :
    QuantumCausalCircuit.expectation (projector x.length)
      ((unitary x.length : Module.End ℂ _) (input x))=(born x:ℂ) :=
  ReversibleLine.Quantum.detector_expectation _ _ _

theorem born_count (x : Word) : born x=(Nat.card (Masks x true):ℝ)/(2:ℝ)^x.length := by
  classical
  rw [born,input,born_amplitudes]
  simp only [amplitude_mass,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
    nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  ring

/-- The complete quantum output can be reversed without knowing any mask
or its verdict. This inverse takes the full coherent state as its input. -/
theorem undo (n : ℕ) (ψ : H n) :
    (↑((unitary n)⁻¹) : Module.End ℂ (H n)) ((unitary n : Module.End ℂ (H n)) ψ)=ψ := by
  rw [←Module.End.mul_apply,Units.inv_mul]
  rfl

end
end PhysicalPnp.VerifierProjectionLine.Superposition
