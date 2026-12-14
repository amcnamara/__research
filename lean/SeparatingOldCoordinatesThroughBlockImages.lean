import Mathlib.Tactic

namespace SeparatingOldCoordinatesThroughBlockImages

/-- A local discrepancy from a polynomial evaluation cannot simultaneously
    be an old symbol determined by a few other positions. -/
theorem shortRelation {I P S F : Type*} [Zero S] [Zero F] (near : I → Set I)
    (input : P → I → S) (residual : P → I → F)
    (depends : ∀ i f g, input f i = input g i → residual f i = residual g i)
    (vanishes : ∀ i f, input f i = 0 → residual f i = 0)
    (relation : ∀ i f, (∀ j ∈ near i, residual f j = 0) → residual f i = 0)
    (interpolate : ∀ i f, ∃ g, input g i = input f i ∧ ∀ j ∈ near i, input g j = 0)
    (f : P) (i : I) : residual f i = 0 := by
  obtain ⟨g, eq, hs⟩ := interpolate i f
  rw [← depends i g f eq]
  exact relation i g (fun j hj => vanishes j g (hs j hj))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In the supplied vector space let G be the union of the tested images,
    W the shortened space, g the true old coordinate and f the observable
    obtained from a single restriction of a check. Agreement is only
    required on zeros inside W. -/
theorem recoveredZero (g f : V →ₗ[K] K) (G : Set V) (W : Submodule K V)
    (killed : ∀ v ∈ G, g v = 0)
    (faithful : ∀ w ∈ W, f w = 0 ↔ g w = 0)
    (x : V) (hx : x ∈ Submodule.span K G ⊔ W) :
    g x = 0 ↔ x ∈ Submodule.span K G ⊔ (W ⊓ LinearMap.ker f) := by
  have hker : Submodule.span K G ≤ LinearMap.ker g :=
    Submodule.span_le.mpr (fun v hv => LinearMap.mem_ker.mpr (killed v hv))
  constructor
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    intro h
    rw [map_add, LinearMap.mem_ker.mp (hker ha), zero_add] at h
    exact Submodule.mem_sup.mpr
      ⟨a, ha, b, ⟨hb, LinearMap.mem_ker.mpr ((faithful b hb).mpr h)⟩, rfl⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add, LinearMap.mem_ker.mp (hker ha), zero_add]
    exact (faithful b hb.1).mp (LinearMap.mem_ker.mp hb.2)

#print axioms shortRelation
#print axioms recoveredZero
end SeparatingOldCoordinatesThroughBlockImages
