import Mathlib.Tactic

open Finset

namespace ManyLateParityMisses

/-- Linear and squared moments have the same summed bound. No pointwise
    domination of the linear moment by the squared one is required. -/
theorem manyMiss {ι : Type} (I : Finset ι)
    (e c a z : ι → ℝ) (d u : ℝ)
    (residual : ∑ i ∈ I, e i ^ 2 ≤ d)
    (square : ∑ i ∈ I, c i ^ 2 ≤ u)
    (first : ∑ i ∈ I, z i ≤ u)
    (block : ∀ i ∈ I, a i ≤ e i ^ 2 + 2 * (e i * c i) + z i) :
    ∑ i ∈ I, a i ≤ (Real.sqrt d + Real.sqrt u)^2 := by
  have hd : 0 ≤ d := (sum_nonneg fun _ _ => sq_nonneg _).trans residual
  have hu : 0 ≤ u := (sum_nonneg fun _ _ => sq_nonneg _).trans square
  have hc := (Real.sum_mul_le_sqrt_mul_sqrt I e c).trans
    (mul_le_mul (Real.sqrt_le_sqrt residual) (Real.sqrt_le_sqrt square)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply (sum_le_sum block).trans
  simp only [sum_add_distrib, ← mul_sum]
  rw [add_sq, Real.sq_sqrt hd, Real.sq_sqrt hu]
  linarith

/-- With u at most M/m and a deficit at most m, the square-root loss
    costs at most twice the bias mass M, however small it is. -/
theorem rare {d u M L m : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hL : L ≤ m) (huM : u * m ≤ M)
    (estimate : M * L ≤ (Real.sqrt d + Real.sqrt u)^2) :
    M * (L - 2) ≤ d := by
  by_cases he : M * L ≤ 2 * M
  · linarith
  have hpos : 0 < M := lt_of_le_of_ne hM (by rintro h; rw [← h] at he; simp at he)
  have hl : 0 < L := by nlinarith
  have hh : M * L * u ≤ M ^ 2 := by
    calc
      _ = M * (u * L) := by ring
      _ ≤ M * M := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hL hu).trans huM) hM
      _ = M ^ 2 := (sq _).symm
  have hmul : Real.sqrt (M * L) * Real.sqrt u ≤ M := by
    rw [← Real.sqrt_mul (mul_nonneg hM hl.le)]
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq hM)
  have hs : Real.sqrt (M * L) ≤ Real.sqrt d + Real.sqrt u :=
    (Real.sqrt_le_sqrt estimate).trans_eq (Real.sqrt_sq (by positivity))
  have hneg : Real.sqrt (M * L) - Real.sqrt u ≤ Real.sqrt d := by linarith
  by_cases ht : Real.sqrt (M * L) ≤ Real.sqrt u
  · have hsmall := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (M * L))
    nlinarith [Real.sq_sqrt (mul_nonneg hM hl.le)]
  have hsquare := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge ht)) hneg 2
  nlinarith [Real.sq_sqrt (mul_nonneg hM hl.le), Real.sq_sqrt hu, Real.sq_sqrt hd]

#print axioms manyMiss
#print axioms rare

end ManyLateParityMisses
