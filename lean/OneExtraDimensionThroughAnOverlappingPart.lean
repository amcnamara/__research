import Mathlib.Tactic

namespace OneExtraDimensionThroughAnOverlappingPart

open Module
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

-- Append the value of f only on columns of the first part. Any witness
-- in both spans detected by f gives one extra global dimension.
theorem crossing [FiniteDimensional K E] (U V : Submodule K E)
    (f : E →ₗ[K] K) (x : E) (hu : x ∈ U) (hv : x ∈ V) (nz : f x ≠ 0) :
    let a := (LinearMap.id : E →ₗ[K] E).prod f
    let b := (LinearMap.id : E →ₗ[K] E).prod (0 : E →ₗ[K] K)
    finrank K (U.map a) = finrank K U ∧
    finrank K (V.map b) = finrank K V ∧
    finrank K (U.map a ⊔ V.map b : Submodule K (E × K)) =
      finrank K (U ⊔ V : Submodule K E) + 1 := by
  intro a b
  have ia : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  have ib : Function.Injective b := fun _ _ h => congrArg Prod.fst h
  have ra := (U.equivMapOfInjective a ia).finrank_eq.symm
  have rb := (V.equivMapOfInjective b ib).finrank_eq.symm
  refine ⟨ra,rb,?_⟩
  let S := U ⊓ V
  have cap : U.map a ⊓ V.map b = (S ⊓ LinearMap.ker f).map a := by
    apply le_antisymm
    · intro y hy
      obtain ⟨u,h₁,e₁⟩ := hy.1
      obtain ⟨v,h₂,e₂⟩ := hy.2
      have h := e₁.trans e₂.symm
      have same : u = v := congrArg Prod.fst h
      have zero : f u = 0 := congrArg Prod.snd h
      exact ⟨u, ⟨⟨h₁,same.symm ▸ h₂⟩,zero⟩,e₁⟩
    · rintro y ⟨u,⟨⟨h₁,h₂⟩,h₃⟩,e⟩
      have eq : b u = a u := Prod.ext rfl (LinearMap.mem_ker.mp h₃).symm
      exact ⟨⟨u,h₁,e⟩,⟨u,h₂,eq.trans e⟩⟩
  have onto : S.map f = ⊤ := by
    apply top_unique
    intro y _
    refine ⟨(y / f x) • x, S.smul_mem _ ⟨hu,hv⟩, ?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ y nz]
  -- Restrict rank-nullity to S as in CostOfEnlargingPolarContractions.local_rank.
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_eq,
      Submodule.range_subtype, onto, finrank_top, finrank_self] at h
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (U.map a) (V.map b)
  rw [ra, rb, cap,
      ← ((S ⊓ LinearMap.ker f).equivMapOfInjective a ia).finrank_eq] at h₁
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq U V
  unfold S at *
  omega

#print axioms crossing

end OneExtraDimensionThroughAnOverlappingPart
