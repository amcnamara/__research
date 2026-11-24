import PhysicalPnp.QuantumSearchRegisterExact

/-! Which preparations attain the one-query density bound? Unit vectors of
any tight frame with frame constant four supply exact advice, including
unions of four different orthonormal bases. The same analysis isometry
and one fixed reflection serve all targets. -/

namespace PhysicalPnp.QuantumSearchFrame

open QuantumSearchHybrid (State pack flip success)
open QuantumSearchRegister (Memory Device mode)
open scoped InnerProductSpace

noncomputable section
variable {A X : Type*} [Fintype A] [Fintype X]

structure Frame (A X : Type*) [Fintype A] [Fintype X] where
  ket : X→Memory A
  normalized : ∀i,‖ket i‖=1
  tight : ∀z : Memory A,(∑i,‖⟪ket i,z⟫_ℂ‖^2)=4*‖z‖^2

def load (f : Frame A X) : Memory A →ₗᵢ[ℂ] State X ℂ where
  toFun z := pack (fun i=>(1/2:ℂ)*⟪f.ket i,z⟫_ℂ)
  map_add' z v := by ext i; simp [pack,inner_add_right,mul_add]
  map_smul' c z := by ext i; simp [pack,inner_smul_right]; ring
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑i,‖(1/2:ℂ)*⟪f.ket i,z⟫_ℂ‖^2)=_
    calc
      _ = (1/4:ℝ)*∑i,‖⟪f.ket i,z⟫_ℂ‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul,mul_pow]
        norm_num
      _ = _ := by rw [f.tight]; ring

def image (f : Frame A X) := LinearMap.range (load f).toLinearMap

def device (f : Frame A X) : Device A X ℂ :=
  ⟨load f,fun _=>(Submodule.reflection (image f)).toLinearIsometry⟩

variable [DecidableEq X]

private theorem projection (f : Frame A X) (i : X) :
    ((image f).orthogonalProjection (mode i) : State X ℂ)=(1/2:ℂ) • load f (f.ket i) := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact (image f).smul_mem _ ⟨f.ket i,rfl⟩
  · rintro v ⟨z,rfl⟩
    change ⟪mode i - (1/2:ℂ) • load f (f.ket i),load f z⟫_ℂ=0
    rw [inner_sub_left,inner_smul_left,(load f).inner_map_map,mode,EuclideanSpace.inner_single_left]
    change (starRingEnd ℂ 1)*((1/2:ℂ)*⟪f.ket i,z⟫_ℂ) - _=0
    simp [show starRingEnd ℂ (2:ℂ)=2 by rw [map_ofNat]]

private theorem flipped (f : Frame A X) (i : X) :
    flip i (load f (f.ket i))=load f (f.ket i)-mode i := by
  ext1 j
  by_cases eq : j=i
  · subst j
    have val : load f (f.ket i) i=1/2 := by
      change (1/2:ℂ)*⟪f.ket i,f.ket i⟫_ℂ=1/2
      rw [inner_self_eq_norm_sq_to_K,f.normalized]; norm_num
    simp [QuantumSearchHybrid.flip,pack,val,mode,EuclideanSpace.single_apply]; ring
  · simp [QuantumSearchHybrid.flip,pack,mode,EuclideanSpace.single_apply,eq,Ne.symm eq]

private theorem phase_on (f : Frame A X) (i : X) (z : Memory A) :
    flip i (load f z)=load f z - ⟪f.ket i,z⟫_ℂ • mode i := by
  ext1 j
  by_cases eq : j=i
  · subst j
    rw [show QuantumSearchHybrid.flip i (load f z) i = -(load f z i) by simp [QuantumSearchHybrid.flip,pack]]
    change -((1/2:ℂ)*⟪f.ket i,z⟫_ℂ) = (1/2:ℂ)*⟪f.ket i,z⟫_ℂ - ⟪f.ket i,z⟫_ℂ*(mode i i)
    simp [mode,EuclideanSpace.single_apply]; ring
  · simp [QuantumSearchHybrid.flip,pack,mode,EuclideanSpace.single_apply,eq,Ne.symm eq]

/-- On an imperfect pure preparation, the output amplitude at the target
is exactly its overlap with the intended advice ket. -/
theorem final_address (f : Frame A X) (i : X) (z : Memory A) :
    QuantumSearchRegister.finalState (device f) 1 i z i=⟪f.ket i,z⟫_ℂ := by
  change (image f).reflection (flip i (load f z)) i=_
  have fixed : (image f).reflection (load f z)=load f z :=
    Submodule.reflection_mem_subspace_eq_self (K:=image f) ⟨z,rfl⟩
  rw [phase_on,map_sub,map_smul,fixed,Submodule.reflection_apply,projection,
    two_nsmul,←add_smul,show (1/2+1/2:ℂ)=1 by norm_num,one_smul]
  change (1/2:ℂ)*⟪f.ket i,z⟫_ℂ-⟪f.ket i,z⟫_ℂ*((1/2:ℂ)*⟪f.ket i,f.ket i⟫_ℂ-mode i i)=_
  rw [inner_self_eq_norm_sq_to_K,f.normalized]
  simp [mode,EuclideanSpace.single_apply]; ring

theorem final_ket (f : Frame A X) (i : X) :
    QuantumSearchRegister.finalState (device f) 1 i (f.ket i)=mode i := by
  change (image f).reflection (flip i (load f (f.ket i)))=_
  have fixed : (image f).reflection (load f (f.ket i))=load f (f.ket i) :=
    Submodule.reflection_mem_subspace_eq_self (K:=image f) ⟨f.ket i,rfl⟩
  rw [flipped,map_sub,fixed,Submodule.reflection_apply,projection]
  rw [two_nsmul,←add_smul]
  norm_num

theorem perfect (f : Frame A X) (i : X) :
    success (QuantumSearchRegister.reader (device f) (f.ket i) (f.normalized i)) 1 i=1 := by
  unfold success
  rw [←QuantumSearchRegister.final_eq,final_ket]
  simp [mode,EuclideanSpace.single_apply]

/-- Four orthonormal bases can be chosen independently. Basis choices may
be incompatible measurements on the advice register. -/
def fourBases (b : Fin 4→OrthonormalBasis A ℂ (Memory A)) : Frame A (Fin 4×A) where
  ket i := b i.1 i.2
  normalized i := (b i.1).orthonormal.1 i.2
  tight z := by
    rw [Fintype.sum_prod_type]
    simp_rw [OrthonormalBasis.sum_sq_norm_inner]
    simp

end
end PhysicalPnp.QuantumSearchFrame
