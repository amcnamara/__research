import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/- An odd-power label of an unknown word. The constant-coordinate
   hypothesis only excludes subsets of odd cardinality. -/
namespace UnknownAddressChanges

open Finset Matrix
variable {K : Type*} [CommRing K] [IsDomain K] [CharP K 2]

theorem noVanishing {m : ℕ} (hm : 0 < m) (b : Fin m → K)
    (hb : Function.Injective b) (hzero : (∑ _ : Fin m, (1 : K)) = 0)
    (hodd : ∀ i : ℕ, i < m → Odd i → (∑ x : Fin m, b x ^ i) = 0) :
    False := by
  have hall : ∀ i : ℕ, i < m → (∑ x : Fin m, b x ^ i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases Nat.even_or_odd i with ⟨k, hk⟩ | ho
      · by_cases hz : i = 0
        · simpa [hz] using hzero
        have hs := ih k (by omega) (by omega)
        have hp := congrArg (fun a : K => a ^ 2) hs
        rw [show i = k * 2 by omega]
        simpa only [sum_pow_char, pow_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hp
      · exact hodd i hi ho
  have hmul : (fun _ : Fin m => (1 : K)) ᵥ* vandermonde b = 0 := by
    ext i
    simpa [vecMul, dotProduct, vandermonde_apply] using hall i.val i.isLt
  have he := eq_zero_of_vecMul_eq_zero (det_vandermonde_ne_zero_iff.mpr hb) hmul
  exact one_ne_zero (congrFun he ⟨0, hm⟩)

#print axioms noVanishing

section Gram

open scoped RealInnerProductSpace
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]
variable (u : I → V) (hu : ∀ i, ‖u i‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hM : Fintype.card I * ε ≤ 1)
    (hoff : ∀ i j, i ≠ j → |⟪u i, u j⟫| ≤ ε)

include hu hε hM hoff in
theorem nearOrtho (v : V) (hv : ‖v‖ = 1) :
    (∑ i, ⟪u i, v⟫ ^ 2) ≤ 2 := by
  classical
  let a := fun i => ⟪u i, v⟫
  let w := ∑ i, a i • u i
  let S := ∑ i, a i ^ 2
  have h : ⟪w, v⟫ = S := by
    simp [w, S, sum_inner, real_inner_smul_left, a, sq]
  have h1 : S ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← h, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs, hv, mul_one] using norm_inner_le_norm (𝕜 := ℝ) w v) 2
  have h2 : ‖w‖ ^ 2 ≤ S + ε * (∑ i, |a i|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = ∑ i, ∑ j, a i * (a j * ⟪u i, u j⟫) := by
        simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (u j)]
      _ ≤ ∑ i, ∑ j, ((if j = i then a i ^ 2 else 0) + ε * (|a i| * |a j|)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases eq : j = i
        · subst j
          simp only [real_inner_self_eq_norm_sq, hu, one_pow, mul_one, if_true, sq]
          exact le_add_of_nonneg_right (by positivity)
        · rw [if_neg eq, zero_add, ← mul_assoc, mul_comm ε, ← abs_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hoff i j (Ne.symm eq)) (abs_nonneg _)
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, S, ← mul_sum,
          ← sum_mul, sq]
  have h3 : (∑ i, |a i|) ^ 2 ≤ Fintype.card I * S := by
    simpa [S] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) (fun i => |a i|)
  change S ≤ 2
  have hs : 0 ≤ S := by unfold S; exact sum_nonneg fun _ _ => sq_nonneg _
  have ht : ε * (∑ i, |a i|) ^ 2 ≤ S :=
    (mul_le_mul_of_nonneg_left h3 hε).trans (by
      rw [← mul_assoc, mul_comm ε]
      exact mul_le_of_le_one_left hs hM)
  nlinarith

include hu hε hM hoff in
theorem orbitBound (W : Submodule ℝ V) [FiniteDimensional ℝ W] (y : I → W)
    (hy : ∀ i, ‖y i‖ ≤ 1) (c : ℝ) (hc : ∀ i, ⟪u i, (y i : V)⟫ = c) :
    (Fintype.card I : ℝ) * c ^ 2 ≤ 2 * Module.finrank ℝ W := by
  classical
  let B := stdOrthonormalBasis ℝ W
  have step (i : I) : c ^ 2 ≤ ∑ j, ⟪u i, (B j : V)⟫ ^ 2 := by
    have hc' : c = ∑ j, ⟪u i, (B j : V)⟫ * ⟪B j, y i⟫ := by
      calc
        c = ⟪u i, ((∑ j, ⟪B j, y i⟫ • B j : W) : V)⟫ := by
          rw [B.sum_repr', hc]
        _ = _ := by
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum,
            real_inner_smul_right, mul_comm]
    rw [hc']
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    apply mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _)
    have ht : ∑ j, ⟪B j, y i⟫ ^ 2 = ‖y i‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using B.sum_sq_norm_inner (y i)
    rw [ht]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
  calc
    _ = ∑ _ : I, c ^ 2 := by simp
    _ ≤ ∑ i, ∑ j, ⟪u i, (B j : V)⟫ ^ 2 := sum_le_sum fun i _ => step i
    _ = ∑ j, ∑ i, ⟪u i, (B j : V)⟫ ^ 2 := sum_comm
    _ ≤ ∑ _ : Fin (Module.finrank ℝ W), (2 : ℝ) :=
      sum_le_sum fun j _ => nearOrtho u hu hε hM hoff _ (B.orthonormal.1 j)
    _ = _ := by simp [mul_comm]

#print axioms orbitBound
end Gram
end UnknownAddressChanges
