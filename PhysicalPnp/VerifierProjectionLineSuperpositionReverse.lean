import PhysicalPnp.VerifierProjectionLineSuperposition

/-! Applying the physical inverse after an accepting projection preserves
only the mask amplitudes selected by that measurement. The full unmeasured
output instead recovers the complete input by `Superposition.undo`. -/
namespace PhysicalPnp.VerifierProjectionLine.Superposition

open QuantumSearchRegister (mode)
open scoped BigOperators InnerProductSpace
open private accept label label_injective projected_state from
  PhysicalPnp.VerifierProjectionLineSuperposition

attribute [local irreducible] BinarySATMembership.verifier unitary projector Clean.prepared

noncomputable section

attribute [local instance] instDecidableEqProdAlphabetBool

/-- The unnormalized accepted component, transported back to the input. -/
def retained (x : Word) (a : Mask x.length→ℂ) : H x.length :=
  (↑((unitary x.length)⁻¹) : Module.End ℂ _) (projector x.length
    ((unitary x.length : Module.End ℂ _) (state x a)))

theorem retained_eq (x : Word) (a : Mask x.length→ℂ) :
    retained x a=state x (fun m=>if BinarySATVerifier.accepts x (List.ofFn m) then a m else 0) := by
  unfold retained
  let selected (m : Mask x.length) := if accept x m then a m else 0
  have h : projector x.length ((unitary x.length : Module.End ℂ _) (state x a))=
      (unitary x.length : Module.End ℂ _) (state x selected) :=
    (projected_state x a).trans (evolve x selected).symm
  rw [h,undo]
  rfl

theorem retained_mass (x : Word) (a : Mask x.length→ℂ) :
    ‖retained x a‖^2=‖projector x.length ((unitary x.length : Module.End ℂ _) (state x a))‖^2 := by
  rw [retained_eq,state_mass,born_amplitudes]
  apply Finset.sum_congr rfl
  intro m _
  cases BinarySATVerifier.accepts x (List.ofFn m) <;> simp

private theorem masked_inner {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (e : I→A) (inj : Function.Injective e) (a : I→ℂ) (keep : I→Bool) :
    ⟪∑i,a i • mode (e i),∑i,(if keep i then a i else 0) • mode (e i)⟫_ℂ=
      ((∑i,if keep i then ‖a i‖^2 else 0:ℝ):ℂ) := by
  have o : Orthonormal ℂ (fun i=>mode (e i)) :=
    (EuclideanSpace.orthonormal_single (ι:=A) (𝕜:=ℂ)).comp e inj
  rw [o.inner_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases keep i <;> simp [RCLike.conj_mul]

theorem retained_overlap (x : Word) (a : Mask x.length→ℂ) :
    ⟪state x a,retained x a⟫_ℂ=
      ((‖projector x.length ((unitary x.length : Module.End ℂ _) (state x a))‖^2:ℝ):ℂ) := by
  rw [retained_eq,born_amplitudes]
  unfold state
  exact masked_inner _ (label_injective x (fun _=>false)) a (accept x)

/-- Every fixed raw public word has a rejected private mask, even at length zero. -/
theorem born_lt_one (x : Word) : born x<1 := by
  classical
  rw [born_count,div_lt_one (by positivity)]
  have rejected : BinarySATVerifier.accepts x (List.ofFn (fun _ : Fin x.length=>true))=false := by
    rw [List.ofFn_const,←read_eq x _ (by simp)]
    exact all_ones_false x
  have h := Fintype.card_subtype_lt (α:=Mask x.length)
    (p:=fun m=>BinarySATVerifier.accepts x (List.ofFn m)=true)
    (x:=fun _=>true) (Bool.eq_false_iff.mp rejected)
  rw [Nat.card_eq_fintype_card]
  simpa only [Mask,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.cast_lt (α:=ℝ)).mpr h

/-- Unitary inversion of the accepted component cannot return the original
uniform state. For unsatisfiable inputs this component is the zero vector. -/
theorem projection_loses (x : Word) :
    retained x (fun _=>amplitude x.length)≠input x := by
  intro h
  have sq : ‖retained x (fun _=>amplitude x.length)‖^2=born x := by
    unfold born input
    exact retained_mass x _
  rw [h,input_norm,one_pow] at sq
  exact (born_lt_one x).ne sq.symm

theorem conditional_norm (x : Word) (positive : 0<born x) :
    ‖((((Real.sqrt (born x))⁻¹:ℝ):ℂ) • retained x (fun _=>amplitude x.length))‖=1 := by
  have mass : ‖retained x (fun _=>amplitude x.length)‖^2=born x := by
    unfold born input
    exact retained_mass x _
  have root := congrArg Real.sqrt mass
  rw [Real.sqrt_sq (norm_nonneg _)] at root
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),root,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr positive).ne']

/-- The squared overlap of the original uniform state with its normalized
accepting component is the observable success fraction. -/
theorem conditional_overlap (x : Word) (positive : 0<born x) :
    ‖⟪input x, ((((Real.sqrt (born x))⁻¹:ℝ):ℂ) • retained x (fun _=>amplitude x.length))⟫_ℂ‖^2=born x := by
  have h : ⟪input x,retained x (fun _=>amplitude x.length)⟫_ℂ=(born x:ℂ) := by
    unfold born input
    exact retained_overlap x _
  rw [inner_smul_right,h,norm_mul,mul_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg positive.le,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt positive.le]
  field_simp
  ring

end
end PhysicalPnp.VerifierProjectionLine.Superposition
