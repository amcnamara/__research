import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Direct probabilities from a single prefix of a monotone sweep.
No division by outcome mass. The real vector space may include all work. -/
open Finset
namespace OnePrefixOfMonotoneClauseReflections
noncomputable section

theorem disjoint {S Y E : Type} [DecidableEq Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Finset S) (ball : S → Finset Y)
    (hd : T.toSet.PairwiseDisjoint ball)
    (v : Y → E) (a : S → Y → ℝ) (M : ℝ)
    (bound : ∀ s ∈ T, (∑ y ∈ ball s, a s y ^ 2) ≤ M) :
    (∑ s ∈ T, ‖∑ y ∈ ball s, a s y • v y‖ ^ 2) ≤
      M * (∑ y ∈ T.biUnion ball, ‖v y‖ ^ 2) := by
  rw [sum_biUnion hd, mul_sum]
  apply sum_le_sum
  intro s hs
  calc
    _ ≤ (∑ y ∈ ball s, ‖a s y • v y‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ y ∈ ball s, |a s y| * ‖v y‖)^2 := by simp [norm_smul]
    _ ≤ (∑ y ∈ ball s, |a s y| ^ 2) * (∑ y ∈ ball s, ‖v y‖ ^ 2) :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      simp_rw [sq_abs]
      exact mul_le_mul_of_nonneg_right (bound s hs) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The operation after each slope change preserves the target norm.
The squared payment on the chord is at most M times length squared
times measured mass. The lengths need not be equal or positive. -/
theorem sample (n : ℕ) (h w p r err : ℕ → ℝ) (M : ℝ)
    (hw : ∀ i ∈ range n, 0 ≤ w i)
    (localFee : ∀ i ∈ range n, r i ^ 2 ≤ M * w i ^ 2 * p i)
    (movement : ∀ i ∈ range n, h (i+1) - h i ≤ r i + err i)
    (hp : h 0 + (∑ i ∈ range n, err i) ≤ h n) :
    (h n - (h 0 + ∑ i ∈ range n, err i)) ^ 2 ≤
      M * (∑ i ∈ range n, w i) * (∑ i ∈ range n, w i * p i) := by
  have move := sum_le_sum movement
  rw [sum_range_sub, sum_add_distrib] at move
  let x (i : ℕ) := Real.sqrt (w i)
  let y (i : ℕ) := r i / x i
  have xq (i : ℕ) (hi : i ∈ range n) : x i ^ 2 = w i := Real.sq_sqrt (hw i hi)
  have zeros (i : ℕ) (hi : i ∈ range n) (e : x i = 0) : w i = 0 := by
    rw [← xq i hi, e]
    simp
  have xy : ∑ i ∈ range n, x i * y i = ∑ i ∈ range n, r i := by
    refine sum_congr rfl fun i hi => ?_
    by_cases hz : x i = 0
    · have hz' := localFee i hi
      rw [zeros i hi hz] at hz'
      rw [hz, zero_mul]
      nlinarith
    · exact mul_div_cancel₀ _ hz
  have ys : (∑ i ∈ range n, y i ^ 2) ≤ M * ∑ i ∈ range n, w i * p i := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i hi
    dsimp [y]
    rw [div_pow, xq i hi]
    rcases (hw i hi).eq_or_lt with hz|hz
    · simp [← hz]
    · rw [div_le_iff₀ hz]
      exact (localFee i hi).trans_eq (by ring)
  have cs := sum_mul_sq_le_sq_mul_sq (range n) x y
  rw [xy, sum_congr rfl xq] at cs
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hp)
    (show h n - (h 0 + ∑ i ∈ range n, err i) ≤ ∑ i ∈ range n, r i by linarith) 2).trans
    (cs.trans ((mul_le_mul_of_nonneg_left ys (sum_nonneg hw)).trans_eq (by ring)))

end
end OnePrefixOfMonotoneClauseReflections
#print axioms OnePrefixOfMonotoneClauseReflections.disjoint
#print axioms OnePrefixOfMonotoneClauseReflections.sample
