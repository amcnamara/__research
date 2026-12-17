import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two jointly sampled mask statistics. The assumption records just their
mixed Walsh moments through the supported degrees, including the empty set. -/
namespace TiltedMasks
open Finset

variable {Ω D : Type*} [DecidableEq D] [Fintype Ω]

theorem joint (T : Finset D) (wt : Ω → ℝ)
    (x y : Ω → D → ℝ) (c b : D → ℝ)
    (agree : ∀ i ∈ T, ∀ j ∈ T,
       ∑ w, wt w * x w i * y w j = if i = j then b i else 0) :
    ∑ w, wt w * (∑ i ∈ T, c i * x w i) * (∑ j ∈ T, c j * y w j) =
     ∑ i ∈ T, c i ^ 2 * b i := by
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, c i * c j * (∑ w, wt w * x w i * y w j) := by
      conv_rhs => rw [sum_comm]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro w _
      ring
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single_of_mem i hi, agree i hi i hi]
      · simp [pow_two]
      · intro j hj h
        rw [agree i hi j hj, if_neg (Ne.symm h), mul_zero]

theorem excess (j M R L : ℝ) (hj : 0 < j) (hM : 4*j ≤ M)
    (m v : ℝ)
    (hv : j*(2*j-m) ≤ v) (hu : v ≤ 2*j*m)
    (hL : (M-2*j)*m ≤ R*M*L) :
    j ≤ 3*R*L := by
  have hm : 2*j ≤ 3*m := by
    apply le_of_mul_le_mul_left _ hj
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < M by linarith)
  have h0 : 0 ≤ M-2*j := by linarith
  linarith [mul_le_mul_of_nonneg_left hm h0, mul_le_mul_of_nonneg_right hM hj.le]

#print axioms joint
#print axioms excess
end TiltedMasks
