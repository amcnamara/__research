import Mathlib.LinearAlgebra.Dual.Lemmas

namespace CliqueProjection

variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- S lists the missing edges on the clique. E lists the missing edges
on the separate matching. No restriction on mixing coordinates in U. -/
theorem alternative (U : Submodule K A) (z : A) (S : A →ₗ[K] B)
    (E : A →ₗ[K] C)
    (guard : ∀ x, x-z ∈ U → S x = 0 → E x = 0) :
    (∃ f : Module.Dual K B, ∀ x, x-z ∈ U → f (S x) = 1) ∨
    (∀ x y, x-z ∈ U → y-z ∈ U → S x = S y → E x = E y) := by
  by_cases h : S z ∈ U.map S
  · right
    obtain ⟨u,hu,e⟩ := h
    have h₀ : z-u-z ∈ U := by simpa only [sub_right_comm, sub_self, zero_sub] using U.neg_mem hu
    have z₀ := guard (z-u) h₀ (by rw [map_sub,e,sub_self])
    intro x y hx hy eq
    have hw : x-y ∈ U := by simpa only [sub_sub_sub_cancel_right] using U.sub_mem hx hy
    have hz : x-y+(z-u)-z ∈ U := by rw [add_sub_assoc]; exact U.add_mem hw h₀
    have a := guard _ hz (by rw [map_add,map_sub,map_sub,eq,e,sub_self,sub_self,add_zero])
    rw [map_add,z₀,add_zero,map_sub,sub_eq_zero] at a
    exact a
  · left
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
    push_neg at h
    obtain ⟨f,hf,nz⟩ := h
    refine ⟨(f (S z))⁻¹ • f, fun x hx => ?_⟩
    have k := ((Submodule.mem_dualAnnihilator f).mp hf) (S (x-z))
      (Submodule.mem_map.mpr ⟨x-z, hx, rfl⟩)
    rw [map_sub,map_sub,sub_eq_zero] at k
    simp only [LinearMap.smul_apply, smul_eq_mul,k,inv_mul_cancel₀ nz]

#print axioms alternative

end CliqueProjection
