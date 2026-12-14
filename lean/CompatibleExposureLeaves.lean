import Mathlib.Tactic

open Finset

namespace CompatibleExposureLeaves

/-- The incident-edge budget beats the isolated-vertex parity codimension. -/
theorem spareBits {used bits pruned L : ℕ} (charged : used < L)
    (nodes : pruned ≤ 128 * used)
    (edges : 128 * bits ≤ 128 * used + 193 * pruned) :
    bits + 66 ≤ 66 * L + pruned := by omega

/-- Each live leaf costs a hypercontractive failure chance times the
    exact chance of meeting the pruned vertex equations. Weight all trees
    together, using Kraft on the actual answer strings. -/
theorem liveLeaves {ι : Type} [Fintype ι] (bits pruned : ι → ℕ) (L : ℕ)
    (spare : ∀ i, bits i + 66 ≤ 66 * L + pruned i)
    (kraft : ∑ i, ((1 : ℝ) / 2) ^ bits i ≤ (2 : ℝ) ^ L) :
    ∑ i, ((1 : ℝ) / 2) ^ (67 * L + pruned i) ≤ ((1 : ℝ) / 2) ^ 66 := by
  let q : ℝ := 1 / 2
  have nonneg : 0 ≤ q := by norm_num [q]
  have small : q ≤ 1 := by norm_num [q]
  calc
    _ ≤ ∑ i, q ^ (66 + L) * q ^ bits i := by
      refine sum_le_sum fun i _ => ?_
      rw [← pow_add]
      apply pow_le_pow_of_le_one nonneg small
      have h := spare i
      omega
    _ = q ^ (66 + L) * ∑ i, q ^ bits i := (mul_sum _ _ _).symm
    _ ≤ q ^ (66 + L) * (2 : ℝ) ^ L :=
      mul_le_mul_of_nonneg_left kraft (pow_nonneg nonneg _)
    _ = _ := by
      rw [pow_add, mul_assoc, ← mul_pow]
      norm_num [q]

/-- Centering a distance-three radial trial at two square roots of two.
    The sum of the three outer layers is at most three. -/
theorem radial {n s : ℝ} (population : 160 ≤ n) (small : 6 ≤ s) (large : s ≤ 24) :
    (3 - 2 * Real.sqrt 2) * (s + 3)^2 <
      n * ((3 - 2 * Real.sqrt 2) * s - 2 + 3 * Real.sqrt 2 / 4) := by
  let c := 3 - 2 * Real.sqrt 2
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by nlinarith
  have pc : 0 < c := by dsimp [c]; linarith
  have h0 : 0 < c * s - 2 + 3 * Real.sqrt 2 / 4 := by
    nlinarith only [mul_nonneg pc.le (sub_nonneg.mpr small), hi, lo,
      show c = 3 - 2 * Real.sqrt 2 from rfl]
  have h1 : c * 9 ^ 2 < 160 * (c * 6 - 2 + 3 * Real.sqrt 2 / 4) := by
    dsimp [c]
    linarith
  have h2 : 0 ≤ c * ((s - 6) * (148 - s)) :=
    mul_nonneg pc.le (mul_nonneg (by linarith) (by linarith))
  change c * (s + 3)^2 < n * (c * s - 2 + 3 * Real.sqrt 2 / 4)
  have base : 0 < 160 * (c * 6 - 2 + 3 * Real.sqrt 2 / 4) - c * 9 ^ 2 :=
    sub_pos.mpr h1
  have eq : n * (c * s - 2 + 3 * Real.sqrt 2 / 4) - c * (s + 3)^2 =
        (160 * (c * 6 - 2 + 3 * Real.sqrt 2 / 4) - c * 9^2) +
        c * ((s - 6) * (148 - s)) +
        (n - 160) * (c * s - 2 + 3 * Real.sqrt 2 / 4) := by ring
  apply sub_pos.mp
  rw [eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg base h2)
    (mul_nonneg (sub_nonneg.mpr population) h0.le)

#print axioms spareBits
#print axioms liveLeaves
#print axioms radial

end CompatibleExposureLeaves
