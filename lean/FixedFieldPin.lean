import Mathlib.LinearAlgebra.Dual.Defs

/- A binary selector is tested against all bit planes of one or several
   field evaluations. W is their joint binary image. A right inverse can
   be chosen on legal free flips U. -/
namespace FixedFieldPin

variable {V W R F : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R]

def repair (M : V →ₗ[F] W) (U : R →ₗ[F] V) (S : W →ₗ[F] R)
    (τ : V →ₗ[F] F) (v : V) : V →ₗ[F] V :=
  LinearMap.id - U.comp (S.comp (M - τ.smulRight (M v)))

theorem all_tests (M : V →ₗ[F] W) (U : R →ₗ[F] V) (S : W →ₗ[F] R)
    (τ : V →ₗ[F] F) (v : V) (mass : τ v = 1)
    (free : ∀ r, τ (U r) = 0) (right : ∀ w, M (U (S w)) = w) :
    let P := repair M U S τ v
    P v = v ∧ τ.comp P = τ ∧
      ∀ f : W →ₗ[F] F, (f.comp M).comp P = (f (M v)) • τ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [repair, mass]
  · ext x
    simp [repair, free]
  · intro f
    ext x
    simp [repair, right, mul_comm]

/-- A diagonal which equals the represented linear functional remains
    the same function under the pullback of the tensor in every slot. -/
theorem pinned_diagonal (P : V →ₗ[F] V) (v : V)
    (T : (V →ₗ[F] F) → F) (hd : ∀ g, T g = g v)
    (hP : P v = v) (g : V →ₗ[F] F) : T (g.comp P) = T g := by
  rw [hd, hd, LinearMap.comp_apply, hP]

/-- The only new forbidden pair for a free Boolean location. -/
theorem opposite (B : V →ₗ[F] V →ₗ[F] F) (τ : V)
    (collapse : ∀ g, B g g = B g τ) (g : V) : B g (τ - g) = 0 := by
  rw [map_sub, collapse, sub_self]

#print axioms all_tests
#print axioms pinned_diagonal
#print axioms opposite

end FixedFieldPin
