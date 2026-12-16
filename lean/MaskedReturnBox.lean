import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! The two rank restrictions in a four-corner moment and the vector test. -/
namespace MaskedReturnBox
open Module LinearMap

section Rank
variable {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
variable [Module F V] [Module F W] [FiniteDimensional F V]

/-- A restriction in one variable loses at most its codimension. -/
theorem one (f : V →ₗ[F] W) (U : Submodule F V) :
    finrank F (range f) + finrank F U ≤
    finrank F (range (f.comp U.subtype)) + finrank F V := by
  let e : (ker (f.comp U.subtype)) →ₗ[F] ker f :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : Function.Injective e := by
    intro x y eq
    have ee := congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext ee)
  have := LinearMap.finrank_le_finrank_of_injective hin
  have a := finrank_range_add_finrank_ker f
  have b := finrank_range_add_finrank_ker (f.comp U.subtype)
  omega

/-- On a product of even four-bit spaces V take P to be the linear
label sum. Rank in the restricted bilinear sign loses at most twice
the dimension spanned by the pair differences. -/
theorem both (A : V →ₗ[F] Dual F V) (P : V →ₗ[F] W) :
    finrank F (range A) ≤
      finrank F (range ((ker P).subtype.dualMap.comp (A.comp (ker P).subtype))) +
        2 * finrank F (range P) := by
  let U := ker P
  let g : U →ₗ[F] Dual F V := A.comp U.subtype
  have h := one A U
  let f : Dual F V →ₗ[F] Dual F U := U.subtype.dualMap
  have a1 := finrank_range_add_finrank_ker (K := F) (V := ↥(LinearMap.range g)) (V₂ := Dual F U) (f.comp (range g).subtype)
  have he : range (f.comp (range g).subtype) = range (f.comp g) := by
    simp only [LinearMap.range_comp, Submodule.range_subtype]
  rw [he] at a1
  have a2 := finrank_range_add_finrank_ker (K := F) (V := Dual F V) (V₂ := Dual F U) f
  have hy : finrank F (range f) = finrank F U := by
    rw [range_eq_top.mpr (dualMap_surjective_of_injective U.injective_subtype)]
    simp only [finrank_top, Subspace.dual_finrank_eq]
  rw [hy, Subspace.dual_finrank_eq] at a2
  let e : ker (f.comp (range g).subtype) →ₗ[F] ker f :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : Function.Injective e := by
    intro x y eq
    have ee := congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext ee)
  have := LinearMap.finrank_le_finrank_of_injective hin
  have a := finrank_range_add_finrank_ker P
  change finrank F (range A) ≤ finrank F (range (f.comp g)) + _
  change finrank F (range P) + finrank F U = _ at a
  change finrank F (range A) + finrank F U ≤ finrank F (range g) + _ at h
  omega
end Rank

section Box

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Use the real Hilbert structure after turning the complex answer
by a constant phase. The four corners arise on expanding the square
in the final sum. -/
theorem corners (a : I → E) (b : J → E) (k : I → J → ℝ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ i, ∑ j, k i j * ⟪a i, b j⟫) ^ 4 ≤
    (Fintype.card I : ℝ) ^ 2 * (Fintype.card J : ℝ) ^ 2 *
      ∑ j, ∑ l, (∑ i, k i j * k i l) ^ 2 := by
  let v (i : I) := ∑ j, k i j • b j
  let N := (Fintype.card I : ℝ)
  let M := (Fintype.card J : ℝ)
  have ih : ∀ (x y : E), ‖x‖ ≤ 1 → ⟪x, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    intro x y h
    have t := (abs_real_inner_le_norm x y).trans (mul_le_of_le_one_left (norm_nonneg _) h)
    exact sq_le_sq' (abs_le.mp t).1 (abs_le.mp t).2
  have step : (∑ i, ∑ j, k i j * ⟪a i, b j⟫) ^ 2 ≤ N * ∑ i, ‖v i‖ ^ 2 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ⟪a i, v i⟫)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
    have id : ∀ i, ⟪a i, v i⟫ = ∑ j, k i j * ⟪a i, b j⟫ := by
      intro i
      simp only [v, inner_sum, real_inner_smul_right]
    simp_rw [← id]
    exact cs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ih _ _ (ha i))
      (Nat.cast_nonneg _))
  let g (j l : J) := ∑ i, k i j * k i l
  have eq : ∑ i, ‖v i‖ ^ 2 = ∑ j, ∑ l, g j l * ⟪b j, b l⟫ := by
    simp only [← real_inner_self_eq_norm_sq, v, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, g, sum_mul, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun _ _ => by rw [real_inner_comm (b l) (b j)]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun q : J × J => ⟪b q.1, b q.2⟫)
      (fun q => g q.1 q.2)
  have hb2 : (∑ q : J × J, ⟪b q.1, b q.2⟫ ^ 2) ≤ M ^ 2 := by
    calc
      _ ≤ ∑ _q : J × J, (1:ℝ) := by
        refine sum_le_sum fun q _ => (ih _ _ (hb q.1)).trans ?_
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hb q.2) 2
      _ = M ^ 2 := by simp [M, sq]
  have last := cs.trans (mul_le_mul_of_nonneg_right hb2 (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [Fintype.sum_prod_type, mul_comm (inner _ _)] at last
  rw [show 4 = 2*2 by rfl, pow_mul]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) step 2)
  rw [eq, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left last (sq_nonneg _)
end Box

#print axioms corners
#print axioms both
#print axioms one

end MaskedReturnBox
