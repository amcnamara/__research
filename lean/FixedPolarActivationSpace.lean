import Mathlib.Tactic

namespace FixedPolarActivationSpace

variable {F E V W : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Filter by a polar contraction before restricting to the surviving slice.
    The admissible part of the star restricts to zero. -/
theorem filteredImage (T : E →ₗ[F] V) (L : E →ₗ[F] W)
    (A B : Submodule F E) (H : Submodule F V)
    (hA : ∀ x ∈ A, T x ∈ H)
    (hB : ∀ x ∈ B, T x ∈ H → L x = 0) :
    ((A ⊔ B) ⊓ H.comap T).map L = A.map L := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have t : T a + T b ∈ H := by
      rw [← map_add]
      exact ht
    have u : T b ∈ H := by
      simpa using H.sub_mem t (hA a ha)
    exact ⟨a, ha, by rw [map_add, hB b hb u, add_zero]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨Submodule.mem_sup_left ha, hA a ha⟩, rfl⟩

/-- A single unobserved contraction can certify the public test over
    an entire known prefix. No search for that contraction is required. -/
theorem recoverClique (wedge : E → E → V) (X K : Submodule F E)
    (P : Submodule F V) (complete : ∀ x ∈ X, ∀ y ∈ X, wedge x y ∈ P)
    (sub : K ≤ X) (u : E) (hu : u ∈ K) (T : V →ₗ[F] E)
    (lands : ∀ v ∈ P, T v ∈ X) (ev : E → F)
    (contraction : ∀ v, T (wedge u v) = v - ev v • u)
    (v : E) : (∀ k ∈ K, wedge k v ∈ P) ↔ v ∈ X := by
  constructor
  · intro h
    have e := lands _ (h u hu)
    rw [contraction] at e
    simpa using X.add_mem e (X.smul_mem (ev v) (sub hu))
  · exact fun h k hk => complete k (sub hk) v h

omit [Module F W] in
/-- A correction inside the common radical preserves every fixed form
    and solves the current layer using the same difference operator. -/
theorem correctLayer (D : E →ₗ[F] V) (f : E → W)
    (rad : ∀ u, D u = 0 → ∀ v, f (v+u) - f v = f u - f 0)
    (x b : E) (h : D b = 0) (s : f b - f 0 = -f x) :
    D (x+b) = D x ∧ f (x+b) = 0 := by
  constructor
  · rw [map_add, h, add_zero]
  · have e := (rad b h x).trans s
    exact sub_eq_iff_eq_add.mp e |>.trans (neg_add_cancel _)

#print axioms filteredImage
#print axioms recoverClique
#print axioms correctLayer
end FixedPolarActivationSpace
