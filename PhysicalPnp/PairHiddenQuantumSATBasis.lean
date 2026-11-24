import PhysicalPnp.PairHiddenQuantumSATOperators
import PhysicalPnp.PairHiddenQuantumTensor

/-! The unnormalized cycle graph states resolve every complex amplitude
vector. Their squared norm is the common factor 32^b. -/
namespace PhysicalPnp.PairHiddenQuantumSAT
open PairHiddenQuantumTensor (amp)

noncomputable def graph (m : Config b) : State b := fun x=>(amp m x : ℂ)

noncomputable def coefficient (m : Config b) : State b →ₗ[ℂ] ℂ where
  toFun ψ := ∑x,ψ x*graph m x
  map_add' u v := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' s u := by simp [mul_assoc,Finset.mul_sum]

theorem coefficient_graph (k m : Config b) :
    coefficient m (graph k)=if k=m then (32:ℂ)^b else 0 := by
  have h := congrArg (fun z : ℤ=>(z:ℂ)) (PairHiddenQuantumTensor.overlap_eq k m)
  unfold PairHiddenQuantumTensor.overlap at h
  push_cast at h
  exact h

private theorem columns (x y : Config b) :
    (∑m : Config b,graph m x*graph m y)=if x=y then (32:ℂ)^b else 0 := by
  have h := congrArg (fun z : ℤ=>(z:ℂ)) (PairHiddenQuantumTensor.complete_eq x y)
  push_cast at h
  exact h

theorem expansion (ψ : State b) : (∑m,coefficient m ψ • graph m)=(32:ℂ)^b • ψ := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑m : Config b,(∑y : Config b,ψ y*graph m y)*graph m x)=(32:ℂ)^b*ψ x
  have each (y : Config b) : (∑m : Config b,ψ y*graph m y*graph m x)=ψ y*(if y=x then (32:ℂ)^b else 0) := by
    simp only [mul_assoc,←Finset.mul_sum,columns]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [each,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact mul_comm ..

theorem graph_ne_zero (m : Config b) : graph m≠0 := by
  intro nz
  have eq := coefficient_graph m m
  rw [nz,map_zero,if_pos rfl] at eq
  exact (pow_ne_zero b (by norm_num : (32:ℂ)≠0)) eq.symm

theorem coefficient_ne_zero (ψ : State b) (nz : ψ≠0) : ∃m,coefficient m ψ≠0 := by
  by_contra! all
  have h := expansion ψ
  simp only [all,zero_smul,Finset.sum_const_zero] at h
  exact nz ((smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero b (by norm_num)))

/-- Equality on the graph basis determines a linear map on all amplitudes. -/
theorem ext_graph {W : Type*} [AddCommGroup W] [Module ℂ W] (A B : State b→ₗ[ℂ] W)
    (same : ∀m,A (graph m)=B (graph m)) : A=B := by
  apply LinearMap.ext
  intro ψ
  apply smul_right_injective W (pow_ne_zero b (by norm_num : (32:ℂ)≠0))
  calc
    (32:ℂ)^b • A ψ = A (∑m,coefficient m ψ • graph m) := by rw [expansion,map_smul]
    _ = ∑m,coefficient m ψ • B (graph m) := by simp [same]
    _ = B (∑m,coefficient m ψ • graph m) := by simp
    _ = (32:ℂ)^b • B ψ := by rw [expansion,map_smul]

/-- A diagonal linear operator multiplies every graph-state coefficient by
the corresponding diagonal entry, including for arbitrary superpositions. -/
theorem coefficient_action (T : Op b) (e : Config b→ℂ) (diag : ∀m,T (graph m)=e m • graph m)
    (ψ : State b) (m : Config b) : coefficient m (T ψ)=e m*coefficient m ψ := by
  have op : (coefficient m).comp T=e m • coefficient m := by
    apply ext_graph
    intro k
    simp only [LinearMap.comp_apply,diag,map_smul,LinearMap.smul_apply,smul_eq_mul,coefficient_graph]
    by_cases same : k=m <;> simp [same]
  exact LinearMap.congr_fun op ψ

theorem diagonal_commute (S T : Op b) (u v : Config b→ℂ)
    (s : ∀m,S (graph m)=u m • graph m) (t : ∀m,T (graph m)=v m • graph m) : Commute S T := by
  apply ext_graph
  intro m
  simp only [Module.End.mul_apply,t,map_smul,s,smul_smul,mul_comm]

end PhysicalPnp.PairHiddenQuantumSAT
