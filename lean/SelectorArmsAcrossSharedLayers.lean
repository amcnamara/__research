import Mathlib.Tactic

namespace SelectorArms

variable {K I J V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The coordinate detectors factor through the quotient by the link rows. -/
theorem coversExactly (L : Submodule K V) (p : J → V) (g : I → V) (label : I → J)
    (test : J → V →ₗ[K] K)
    (link : ∀ j, L ≤ LinearMap.ker (test j))
    (yes : ∀ j, test j (p j) = 1)
    (no : ∀ j h, h ≠ j → test j (p h) = 0)
    (diff : ∀ i, g i - p (label i) ∈ L) :
    L ⊔ Submodule.span K (Set.range g) = L ⊔ Submodule.span K (Set.range p) ↔
      Function.Surjective label := by
  constructor
  · intro equal j
    by_contra miss
    have killed : L ⊔ Submodule.span K (Set.range g) ≤ LinearMap.ker (test j) := by
      refine sup_le (link j) (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      have z := LinearMap.mem_ker.mp (link j (diff i))
      rw [map_sub, no j (label i) (fun h => miss ⟨i, h⟩), sub_zero] at z
      exact LinearMap.mem_ker.mpr z
    rw [equal] at killed
    have m : p j ∈ L ⊔ Submodule.span K (Set.range p) :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    exact one_ne_zero ((yes j).symm.trans (LinearMap.mem_ker.mp (killed m)))
  · intro onto
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, diff i, _, Submodule.subset_span
        ⟨label i, rfl⟩, sub_add_cancel _ _⟩
    · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := onto j
      have d : p (label i) - g i ∈ L := by simpa using L.neg_mem (diff i)
      exact Submodule.mem_sup.mpr ⟨_, d, _, Submodule.subset_span
        ⟨i, rfl⟩, sub_add_cancel _ _⟩

#print axioms coversExactly

end SelectorArms
