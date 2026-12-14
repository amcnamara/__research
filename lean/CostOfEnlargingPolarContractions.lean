import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Contraction maps can be read on the whole space while the directions
   are selected on a subspace. The same codimension pays at every step. -/
namespace CostOfEnlargingPolarContractions
open Module

variable {K E W : Type} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup W] [Module K W]

theorem local_rank (P : Submodule K E) (f : E →ₗ[K] W) :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K E) =
    finrank K P := by
  have r := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq P, Submodule.map_comap_eq,
    Submodule.range_subtype] at r
  exact r

theorem step {P Q : Submodule K E} (le : P ≤ Q) (f : E →ₗ[K] W)
    {h : ℕ} (gap : finrank K Q ≤ finrank K P + h) :
    finrank K (Q.map f) ≤ finrank K (P.map f) + h ∧
    finrank K (Q ⊓ LinearMap.ker f : Submodule K E) ≤
      finrank K (P ⊓ LinearMap.ker f : Submodule K E) + h := by
  have u := local_rank P f
  have v := local_rank Q f
  have a := Submodule.finrank_mono (Submodule.map_mono (f := f) le)
  have b := Submodule.finrank_mono
    (inf_le_inf le (le_refl (LinearMap.ker f)))
  omega

def narrow (h : ℕ) (P : Submodule K E) : List (E →ₗ[K] W) → Prop
  | [] => True
  | f :: fs => finrank K (P.map f) ≤ h ∧ narrow h (P ⊓ LinearMap.ker f) fs

theorem enlarge {P Q : Submodule K E} (le : P ≤ Q) {h : ℕ}
    (gap : finrank K Q ≤ finrank K P + h)
    (fs : List (E →ₗ[K] W)) (small : narrow 1 P fs) :
    narrow (1+h) Q fs := by
  induction fs generalizing P Q with
  | nil => trivial
  | cons f fs ih =>
    rw [narrow] at small ⊢
    obtain ⟨a,b⟩ := step le f gap
    exact ⟨a.trans (Nat.add_le_add_right small.1 h),
      ih (inf_le_inf le le_rfl) b small.2⟩

#print axioms local_rank
#print axioms step
#print axioms enlarge
end CostOfEnlargingPolarContractions
