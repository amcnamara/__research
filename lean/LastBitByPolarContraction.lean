import Mathlib.Tactic

namespace LastBitByPolarContraction

/-- In the output quotient an old pair reads the last bit times an arbitrary
prefix. Every other contribution factors through the shorter suffix. -/
theorem lastBitRank (m : ℕ) (F K W : Type*) [Field F] [AddCommGroup K] [Module F K]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (A : K →ₗ[F] W) (L : W →ₗ[F] (Fin (m+2) → F))
    (D : K →ₗ[F] (Fin m → F)) (P : (Fin m → F) →ₗ[F] W)
    (ha : Function.Surjective (L.comp A)) (hp : L.comp P = 0)
    (b : F) :
    m + 2 ≤ Module.finrank F (LinearMap.range (b • A + P.comp D)) ↔ b ≠ 0 := by
  constructor
  · intro h hb
    rw [hb, zero_smul, zero_add] at h
    have sub : LinearMap.range (P.comp D) ≤ LinearMap.range P := by
      rintro _ ⟨x, rfl⟩
      exact ⟨D x, rfl⟩
    have up := (Submodule.finrank_mono sub).trans P.finrank_range_le
    rw [Module.finrank_pi, Fintype.card_fin] at up
    omega
  · intro hb
    let T := b • A + P.comp D
    let proj := L.comp (LinearMap.range T).subtype
    have surj : Function.Surjective proj := by
      intro y
      obtain ⟨x, hx⟩ := ha (b⁻¹ • y)
      have hP : L (P (D x)) = 0 := by
        change (L.comp P) (D x) = 0
        rw [hp]
        rfl
      refine ⟨⟨T x, x, rfl⟩, ?_⟩
      change L (b • A x + P (D x)) = y
      change L (A x) = _ at hx
      rw [map_add, map_smul, hx, hP, add_zero, smul_inv_smul₀ hb]
    have low := proj.finrank_range_le
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_pi, Fintype.card_fin] at low
    exact low

#print axioms lastBitRank
end LastBitByPolarContraction
