import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CoherentAuxiliaryRow
open Finset
open scoped InnerProductSpace

/-- Work in the underlying real space of the complex amplitudes. At fixed
    repetition and height deficits, different insertion counts land in
    orthogonal harmonics. The error at the auxiliary support need not do so. -/
theorem charge {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ι → ℝ) (v e : ι → E) {u δ : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ δ)
    (orth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (scale : ∀ i, |a i| ≤ u * |b i|)
    (aux : ∑ i, ‖b i • v i + e i‖ ^ 2 ≤ 1)
    (err : ∑ i, ‖e i‖ ^ 2 ≤ δ ^ 2) :
    ‖∑ i, a i • v i‖ ≤ u * (1 + δ) := by
  classical
  have hilbert : ‖∑ i, a i • v i‖ ^ 2 = ∑ i, ‖a i • v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, orth i j (Ne.symm hji), mul_zero, mul_zero]
    · exact fun h => (h (mem_univ _)).elim
  let f i := ‖b i • v i + e i‖
  let g i := ‖e i‖
  have cs : ∑ i, f i * g i ≤ δ := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ f g).trans ?_
    have af : Real.sqrt (∑ i, f i ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt aux).trans (le_of_eq Real.sqrt_one)
    have ag : Real.sqrt (∑ i, g i ^ 2) ≤ δ :=
      (Real.sqrt_le_sqrt err).trans (le_of_eq (Real.sqrt_sq hd))
    simpa only [one_mul] using mul_le_mul af ag (Real.sqrt_nonneg _) zero_le_one
  have triangle : ∑ i, (f i + g i) ^ 2 ≤ (1 + δ) ^ 2 := by
    calc
      _ = (∑ i, f i ^ 2) + 2 * (∑ i, f i * g i) + (∑ i, g i ^ 2) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        change ∑ i, f i ^ 2 ≤ 1 at aux
        change ∑ i, g i ^ 2 ≤ δ ^ 2 at err
        linarith
  have bound : ‖∑ i, a i • v i‖ ^ 2 ≤ (u * (1 + δ)) ^ 2 := by
    rw [hilbert, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left triangle (sq_nonneg u))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      _ ≤ u * ‖b i • v i‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (scale i) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa only [add_sub_cancel_right] using norm_sub_le (b i • v i + e i) (e i)) hu
  exact le_of_sq_le_sq bound (by positivity)

#print axioms CoherentAuxiliaryRow.charge
end CoherentAuxiliaryRow
