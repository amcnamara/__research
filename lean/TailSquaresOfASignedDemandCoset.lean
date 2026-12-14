import Mathlib.Tactic

namespace TailSquaresOfASignedDemandCoset

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- One of the two residual columns extends the remaining basis. -/
theorem oneSign (U : Submodule F V) (x t : V) (h : x ∉ U) (two : (2 : F) ≠ 0) :
    x - t ∉ U ∨ -x - t ∉ U := by
  by_contra! e
  have ht : (2 : F) • x ∈ U := by
    rw [two_smul, show x+x = (x-t)-(-x-t) by abel]
    exact U.sub_mem e.1 e.2
  have hh := U.smul_mem (2 : F)⁻¹ ht
  rw [inv_smul_smul₀ two] at hh
  exact h hh

/-- The unknown signed constant leaves only square products. -/
theorem moment (b u : F) :
    (b + u)^2 + 2 * (b + u) * (-u) = b^2 - u^2 := by ring

/-- Injectivity of the mixed part modulo pure products suffices. -/
theorem uniqueMixed (S : Submodule F V) (A : V →ₗ[F] V) (x a b : V)
    (inj : ∀ v, A v ∈ S → v = 0)
    (ha : x + A a ∈ S) (hb : x + A b ∈ S) :
    a = b := by
  apply sub_eq_zero.mp
  apply inj
  rw [map_sub, show A a - A b = (x + A a) - (x + A b) by abel]
  exact S.sub_mem ha hb

/-- If the first endpoint vanishes, the other has at most one bad sign. -/
theorem fillTwo (a b y : F) (ha : a ≠ 0) (hb : b ≠ 0) (two : (2 : F) ≠ 0) :
    ∃ c : F, c*a ≠ 0 ∧ y+c*b ≠ 0 := by
  by_cases h : y + b = 0
  · refine ⟨-1, mul_ne_zero (neg_ne_zero.mpr one_ne_zero) ha, ?_⟩
    intro h'
    exact mul_ne_zero two hb (by linear_combination h - h')
  · exact ⟨1, by simpa, by simpa⟩

end TailSquaresOfASignedDemandCoset
