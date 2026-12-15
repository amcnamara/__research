import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace OneHotHashTransfer

/-- A challenge at width m has signed score a, after multiplying the width
law by q. Its verified success on the requested right side is b, including
the price of any omitted equations. The fourth moment supplies the envelope
a^2 ≤ C v^2 b. This step combines widths without a factor of their number. -/
theorem transfer {ι : Type} (I : Finset ι) (a b v : ι → ℝ) (C δ : ℝ)
    (total : 0 < ∑ i ∈ I, v i) (hc : 0 < C)
    (hv : ∀ i ∈ I, 0 < v i) (hd : 0 ≤ δ)
    (mean : δ ≤ ∑ i ∈ I, a i)
    (envelope : ∀ i ∈ I, a i ^ 2 ≤ C * v i ^ 2 * b i) :
    δ ^ 2 ≤ C * (∑ i ∈ I, v i) * (∑ i ∈ I, v i * b i) := by
  let h := C * ∑ i ∈ I, v i
  have hh : 0 < h := mul_pos hc total
  have step : ∀ i ∈ I, 2 * δ * h * a i - δ^2 * C * v i ≤ h^2 * (v i * b i) := by
    intro i hi
    apply le_of_mul_le_mul_left _ (mul_pos hc (hv i hi))
    nlinarith only [mul_le_mul_of_nonneg_left (envelope i hi) (sq_nonneg h),
      sq_nonneg (h * a i - δ * C * v i)]
  have s := Finset.sum_le_sum step
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at s
  change δ ^ 2 ≤ h * _
  apply le_of_mul_le_mul_left _ hh
  have l := mul_le_mul_of_nonneg_left mean
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hd) hh.le)
  dsimp [h] at *
  nlinarith only [s,l]

/-- If B rows are supplied and a decoder for their uniform law has success
ε, the probability that its one output is the actual plant is ε / λ.
The scaling follows by weighting each nonempty cell by its occupancy. -/
theorem planted {ι : Type} (I : Finset ι) (u count hit hitPlant : ι → ℝ) (L : ℝ)
    (cell : ∀ i ∈ I, count i * hitPlant i = hit i) :
    L * (∑ i ∈ I, u i * count i * hitPlant i) =
      L * ∑ i ∈ I, u i * hit i := by
  congr 1
  exact Finset.sum_congr rfl (fun i hi => by rw [mul_assoc, cell i hi])

#print axioms transfer
#print axioms planted
end OneHotHashTransfer
